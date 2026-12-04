-- Prove2me | solution 1 for RoundOptVSS.Supplement.theorem_7_1_without_computation
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:53:00.067271+00:00
-- url     : https://prove2.me/submissions/5ede2138-7b14-4e2c-ba58-01b6a63d7916

import Mathlib
import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_5c.hex_eb.Def_RoundOptVSS_Supplement_WSSProtocol

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false

/-! Generic utilities: probability, coins, lists, polynomials. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

/-! ## Probability -/

section Prob

variable {α β γ : Type}

theorem uniform_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro a ha
    rw [if_neg]
    intro h
    apply ha
    rw [h]; simp

theorem uniform_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype β).map (Prod.mk a))
      = PMF.uniformOfFintype (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
    · intro b' hb'
      rw [if_neg]
      simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    rw [ENNReal.tsum_eq_zero.2, mul_zero]
    intro b'
    split_ifs with h
    · exact absurd (congrArg Prod.fst h).symm ha'
    · rfl

theorem pmfPi_uniform : ∀ (n : ℕ) (B : Fin n → Type) [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {A : Type} (f : (i : Fin n) → B i → A),
    pmfPi n (fun i => (PMF.uniformOfFintype (B i)).map (f i))
      = (PMF.uniformOfFintype ((i : Fin n) → B i)).map (fun w i => f i (w i)) := by
  intro n
  induction n with
  | zero =>
    intro B _ _ A f
    have h1 : (fun (w : (i : Fin 0) → B i) (i : Fin 0) => f i (w i))
        = Function.const _ (fun i => Fin.elim0 i) := by
      funext w i; exact Fin.elim0 i
    rw [h1, PMF.map_const]
    rfl
  | succ n ih =>
    intro B _ _ A f
    have hU : PMF.uniformOfFintype ((i : Fin (n+1)) → B i)
        = (PMF.uniformOfFintype (B 0 × ((i : Fin n) → B i.succ))).map (Fin.consEquiv B) :=
      (uniform_map_equiv (Fin.consEquiv B)).symm
    rw [hU, ← uniform_prod]
    simp only [pmfPi]
    rw [ih (fun i => B i.succ) (fun i => f i.succ)]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext a
    simp only [Function.comp]
    congr 1
    funext w i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.consEquiv]
    · intro j; simp [Fin.consEquiv]

/-- The typed coin space of a list of moduli. -/
abbrev CoinSp (L : List ℕ) := (k : Fin L.length) → Fin (L.get k - 1 + 1)

def encC {L : List ℕ} (w : CoinSp L) : List ℕ := List.ofFn fun k => (w k).val

theorem coinPMF_eq : ∀ L : List ℕ, coinPMF L = (PMF.uniformOfFintype (CoinSp L)).map encC := by
  intro L
  induction L with
  | nil =>
    have h1 : (encC : CoinSp [] → List ℕ) = Function.const _ [] := by
      funext w; simp [encC]
    rw [h1, PMF.map_const]
    rfl
  | cons N L ih =>
    let e : Fin (N - 1 + 1) × CoinSp L ≃ CoinSp (N :: L) :=
      Fin.consEquiv (fun k : Fin (L.length + 1) => Fin ((N :: L).get k - 1 + 1))
    have hU : PMF.uniformOfFintype (CoinSp (N :: L))
        = (PMF.uniformOfFintype (Fin (N - 1 + 1) × CoinSp L)).map e :=
      (uniform_map_equiv e).symm
    rw [hU, ← uniform_prod]
    simp only [coinPMF]
    rw [ih]
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1
    funext v
    congr 1
    funext w
    simp only [Function.comp, encC]
    symm
    refine (List.ofFn_succ (n := L.length)).trans ?_
    simp [e, Fin.consEquiv]
    exact ⟨rfl, rfl⟩

theorem toOuterMeasure_bind_le (p : PMF α) (f : α → PMF β) (E : Set β) (b : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure E ≤ b) : (p.bind f).toOuterMeasure E ≤ b := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, p a * (f a).toOuterMeasure E ≤ ∑' a, p a * b := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · exact mul_le_mul_right (h a ha) _
        · have : p a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [this]
    _ = b := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem toOuterMeasure_le_of_support (p : PMF α) (s t : Set α)
    (h : ∀ a ∈ p.support, a ∈ s → a ∈ t) : p.toOuterMeasure s ≤ p.toOuterMeasure t := by
  apply PMF.toOuterMeasure_mono
  intro a ha
  exact h a ha.2 ha.1

theorem toOuterMeasure_union_finset {ι : Type} (p : PMF α) (s : Finset ι) (E : ι → Set α) :
    p.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p.toOuterMeasure (E i) :=
  MeasureTheory.measure_biUnion_finset_le s E

theorem one_sub_le_of_compl (p : PMF α) (s bad : Set α) (e : ℝ≥0∞)
    (hbad : p.toOuterMeasure bad ≤ e) (h : ∀ a ∈ p.support, a ∉ bad → a ∈ s) :
    1 - e ≤ p.toOuterMeasure s := by
  rw [tsub_le_iff_right]
  have h1 : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
  have h2 : p.toOuterMeasure Set.univ ≤ p.toOuterMeasure (s ∪ bad) := by
    apply toOuterMeasure_le_of_support
    intro a ha _
    by_cases hb : a ∈ bad
    · exact Or.inr hb
    · exact Or.inl (h a ha hb)
  rw [← h1]
  refine le_trans h2 (le_trans (MeasureTheory.measure_union_le _ _) ?_)
  exact add_le_add le_rfl hbad

/-- Resampling and an invariant statistic. -/
theorem prob_resample_invariant {Ω D O Y : Type} (μ : PMF Ω) (ν : PMF D) (upd : Ω → D → Ω)
    (hres : μ.bind (fun w => ν.map (upd w)) = μ)
    (G : Ω → PMF O) (e : O → Y) (E : Set O) (Q : Ω → D → Y → Prop) (b : ℝ≥0∞)
    (hinv : ∀ w a, (G (upd w a)).map e = (G w).map e)
    (hE : ∀ w a, ∀ o ∈ (G (upd w a)).support, o ∈ E → Q w a (e o))
    (hQ : ∀ w y, ν.toOuterMeasure {a | Q w a y} ≤ b) :
    (μ.bind G).toOuterMeasure E ≤ b := by
  rw [← hres, PMF.bind_bind]
  refine toOuterMeasure_bind_le _ _ _ _ fun w _ => ?_
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply]
  have h1 : ∀ a, (G (upd w a)).toOuterMeasure E
      ≤ ((G w).map e).toOuterMeasure {y | Q w a y} := by
    intro a
    rw [← hinv w a, PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_le_of_support _ _ _ (fun o ho h => hE w a o ho h)
  calc ∑' a, ν a * ((G ∘ upd w) a).toOuterMeasure E
      ≤ ∑' a, ν a * ((G w).map e).toOuterMeasure {y | Q w a y} :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h1 a) _
    _ = ∑' a, ∑' y, ν a * ({y | Q w a y}.indicator ((G w).map e) y) := by
        congr 1; funext a
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
    _ = ∑' y, ∑' a, ν a * ({y | Q w a y}.indicator ((G w).map e) y) := ENNReal.tsum_comm
    _ = ∑' y, ((G w).map e) y * ν.toOuterMeasure {a | Q w a y} := by
        congr 1; funext y
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        congr 1; funext a
        by_cases h : Q w a y
        · rw [Set.indicator_of_mem (show y ∈ {y | Q w a y} from h),
            Set.indicator_of_mem (show a ∈ {a | Q w a y} from h), mul_comm]
        · rw [Set.indicator_of_notMem (show y ∉ {y | Q w a y} from h),
            Set.indicator_of_notMem (show a ∉ {a | Q w a y} from h)]
          simp
    _ ≤ ∑' y, ((G w).map e) y * b := ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hQ w y) _
    _ = b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem uniform_prob_le [Fintype α] [Nonempty α] (s : Set α) (T : Finset α) (k N : ℕ)
    (hs : ∀ a ∈ s, a ∈ T) (hT : T.card ≤ k) (hN : N ≤ Fintype.card α) :
    (PMF.uniformOfFintype α).toOuterMeasure s ≤ (k : ℝ≥0∞) / (N : ℝ≥0∞) := by
  refine le_trans (PMF.toOuterMeasure_mono _ (t := (T : Set α)) (fun a ha => hs a ha.1)) ?_
  rw [PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_inv]
  gcongr

end Prob

/-! ## Lists -/

section Lists

variable {α β γ : Type}

theorem findSome?_flatMap_single (l : List α) (g : α → List β) (f : β → Option γ) (x : α)
    (hx : x ∈ l) (h : ∀ y ∈ l, y ≠ x → (g y).findSome? f = none) :
    (l.flatMap g).findSome? f = (g x).findSome? f := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.flatMap_cons, List.findSome?_append]
    by_cases ha : a = x
    · subst ha
      cases hg : (g a).findSome? f with
      | some v => rfl
      | none =>
        simp only [Option.none_or]
        rw [List.findSome?_eq_none_iff]
        intro b hb
        obtain ⟨y, hy, hby⟩ := List.mem_flatMap.1 hb
        by_cases hya : y = a
        · subst hya
          exact List.findSome?_eq_none_iff.1 hg b hby
        · exact List.findSome?_eq_none_iff.1 (h y (List.mem_cons_of_mem _ hy) hya) b hby
    · rw [h a List.mem_cons_self ha, Option.none_or]
      refine ih ?_ (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.1 hx with h' | h'
      · exact absurd h'.symm ha
      · exact h'

theorem findSome?_flatMap_none (l : List α) (g : α → List β) (f : β → Option γ)
    (h : ∀ y ∈ l, (g y).findSome? f = none) : (l.flatMap g).findSome? f = none := by
  rw [List.findSome?_eq_none_iff]
  intro b hb
  obtain ⟨y, hy, hby⟩ := List.mem_flatMap.1 hb
  exact List.findSome?_eq_none_iff.1 (h y hy) b hby

theorem findSome?_map_none (l : List α) (g : α → β) (f : β → Option γ)
    (h : ∀ y ∈ l, f (g y) = none) : (l.map g).findSome? f = none := by
  rw [List.findSome?_eq_none_iff]
  intro b hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  exact h y hy

theorem findSome?_map_single (l : List α) (g : α → β) (f : β → Option γ) (x : α) (v : γ)
    (hx : x ∈ l) (hv : f (g x) = some v) (h : ∀ y ∈ l, y ≠ x → f (g y) = none) :
    (l.map g).findSome? f = some v := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.findSome?_cons]
    by_cases ha : a = x
    · subst ha; rw [hv]
    · rw [h a List.mem_cons_self ha]
      refine ih ?_ (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.1 hx with h' | h'
      · exact absurd h'.symm ha
      · exact h'

theorem getD_ofFn {n : ℕ} (f : Fin n → α) (d : α) (k : ℕ) (h : k < n) :
    (List.ofFn f).getD k d = f ⟨k, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

end Lists

/-! ## Polynomials -/

section Polys

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

theorem vecOfList_ofFn {k : ℕ} (x : Fin k → 𝔼) : vecOfList k (List.ofFn x) = some x := by
  unfold vecOfList
  rw [if_pos (by simp)]
  congr 1
  funext r
  rw [getD_ofFn _ _ _ r.2]

theorem polyOfList_coeffList (δ : ℕ) (F : 𝔼[X]) (hF : F.natDegree ≤ δ) :
    polyOfList (coeffList δ F) = F := by
  unfold polyOfList coeffList
  rw [List.length_ofFn]
  conv_rhs => rw [F.as_sum_range_C_mul_X_pow' (n := δ + 1) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [getD_ofFn _ _ _ hk]

theorem natDegree_polyOf_le {k : ℕ} (c : Fin (k + 1) → 𝔼) : (polyOf c).natDegree ≤ k := by
  unfold polyOf
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)

theorem natDegree_rowOfCoeffs_le {h t : ℕ} (γ : Fin (t + 1) → Fin h → 𝔼) (c : Fin h) :
    (rowOfCoeffs γ c).natDegree ≤ t :=
  natDegree_polyOf_le (fun l => γ l c)

theorem polyOf_add {k : ℕ} (a b : Fin k → 𝔼) : polyOf (a + b) = polyOf a + polyOf b := by
  unfold polyOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem polyOf_coeff (δ : ℕ) (F : 𝔼[X]) (hF : F.natDegree ≤ δ) :
    polyOf (fun k : Fin (δ + 1) => F.coeff k) = F := by
  unfold polyOf
  conv_rhs => rw [F.as_sum_range_C_mul_X_pow' (n := δ + 1) (by omega)]
  rw [Finset.sum_range]

theorem eval_rowOfCoeffs {h t : ℕ} (γ : Fin (t + 1) → Fin h → 𝔼) (c : Fin h) (z : 𝔼) :
    (rowOfCoeffs γ c).eval z = ∑ l : Fin (t + 1), γ l c * z ^ (l : ℕ) := by
  unfold rowOfCoeffs
  rw [eval_finsetSum]
  simp

theorem coeff_rowOfCoeffs {h t : ℕ} (γ : Fin (t + 1) → Fin h → 𝔼) (c : Fin h) (l : Fin (t + 1)) :
    (rowOfCoeffs γ c).coeff l = γ l c := by
  unfold rowOfCoeffs
  rw [finsetSum_coeff, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [coeff_C_mul_X_pow, if_neg]
    exact fun e => hb (Fin.ext e.symm)
  · simp

variable (I : ICParams 𝔽)

theorem natDegree_interp_le (y : Fin I.h → 𝔼) : (interp I y).natDegree ≤ I.h - 1 := by
  unfold interp
  refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_prod_le _ _) ?_)
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1) fun s _ => ?_) ?_
  · refine le_trans (natDegree_C_mul_le _ _) (natDegree_X_sub_C_le _)
  · simp

theorem eval_interp (hβ : Function.Injective I.β) (y : Fin I.h → 𝔼) (r0 : Fin I.h) :
    (interp I y).eval (algebraMap 𝔽 𝔼 (I.β r0)) = y r0 := by
  unfold interp
  rw [eval_finsetSum, Finset.sum_eq_single r0]
  · rw [eval_mul, eval_C, eval_prod]
    have : ∏ s ∈ Finset.univ.erase r0, eval (algebraMap 𝔽 𝔼 (I.β r0))
        (C (algebraMap 𝔽 𝔼 (I.β r0 - I.β s))⁻¹ * (X - C (algebraMap 𝔽 𝔼 (I.β s)))) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      have hne : I.β r0 - I.β s ≠ 0 :=
        sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hs) (hβ e).symm
      have hne' : algebraMap 𝔽 𝔼 (I.β r0 - I.β s) ≠ 0 := (_root_.map_ne_zero _).2 hne
      rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, ← map_sub]
      exact inv_mul_cancel₀ hne'
    rw [this, mul_one]
  · intro r _ hr
    rw [eval_mul, eval_prod]
    rw [Finset.prod_eq_zero (i := r0) (by simp [Ne.symm hr]) (by simp), mul_zero]
  · simp

theorem val_interp (hβ : Function.Injective I.β) (y : Fin I.h → 𝔼) : val I (interp I y) = y := by
  funext r
  exact eval_interp I hβ y r

theorem val_add (F G : 𝔼[X]) : val (𝔼 := 𝔼) I (F + G) = val I F + val I G := by
  funext r; simp [val]

/-- Two polynomials of degree `≤ t` agreeing at `t + 1` points of a set are equal. -/
theorem poly_eq_of_eval {ι : Type} (J : Finset ι) (v : ι → 𝔼) (hv : Set.InjOn v J) (t : ℕ)
    (hJ : t < J.card) (f g : 𝔼[X]) (hf : f.natDegree ≤ t) (hg : g.natDegree ≤ t)
    (h : ∀ i ∈ J, f.eval (v i) = g.eval (v i)) : f = g := by
  refine eq_of_degrees_lt_of_eval_index_eq J hv ?_ ?_ h
  · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt hf hJ)
  · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt hg hJ)

end Polys

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false

/-! Coins, labels, execution decomposition and message sizes. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-! ## Labels -/

theorem mem_allLabels {n t : ℕ} (L : Label n t) : L ∈ allLabels n t := by
  unfold allLabels
  rw [List.mem_append]
  cases L with
  | W i l => left; simp
  | S i j => right; simp
  | Q i j => right; simp
  | R i j => right; simp

theorem labelIdx_lt {n t : ℕ} (L : Label n t) : labelIdx L < (allLabels n t).length := by
  unfold labelIdx
  exact List.idxOf_lt_length_iff.2 (mem_allLabels L)

theorem labelIdx_inj {n t : ℕ} (L L' : Label n t) (h : labelIdx L = labelIdx L') : L = L' := by
  unfold labelIdx at h
  exact (List.idxOf_inj (mem_allLabels L)).1 h

theorem labelCode_inj {n t : ℕ} (L L' : Label n t) (h : labelCode L = labelCode L') : L = L' := by
  cases L <;> cases L' <;> simp [labelCode, Fin.val_inj] at h <;> simp [h]

theorem length_allLabels_le (n t : ℕ) (ht : t + 1 ≤ n) : (allLabels n t).length ≤ 4 * n ^ 2 := by
  unfold allLabels
  simp [List.length_flatMap, List.map_const']
  nlinarith

/-! ## Coins -/

section Coins

variable (P : Params) (I : ICParams 𝔽)

/-- The moduli of round `r`. -/
noncomputable abbrev Mods (r : Fin 4) : List ℕ := (kindsAt P r).map (modulusOf (𝔼 := 𝔼) I)

/-- Typed coins of one party in round `r`. -/
abbrev Cw (r : Fin 4) : Type := CoinSp (Mods (𝔼 := 𝔼) P I r)

/-- Decoded coins. -/
noncomputable def dec (r : Fin 4) (w : Cw (𝔼 := 𝔼) P I r) : List (WCoin 𝔽 𝔼) :=
  decodeCoins P I r (encC w)

variable {P I}

theorem len_mods (r : Fin 4) : (Mods (𝔼 := 𝔼) P I r).length = (kindsAt P r).length :=
  List.length_map ..

/-- The coordinate of coin `k`. -/
def coord (r : Fin 4) (k : ℕ) (hk : k < (kindsAt P r).length) :
    Fin (Mods (𝔼 := 𝔼) P I r).length :=
  ⟨k, by rw [len_mods]; exact hk⟩

theorem mods_get (r : Fin 4) (k : ℕ) (hk : k < (kindsAt P r).length) :
    (Mods (𝔼 := 𝔼) P I r).get (coord r k hk) = modulusOf (𝔼 := 𝔼) I ((kindsAt P r)[k]) := by
  simp [coord]

theorem dec_getD (r : Fin 4) (w : Cw (𝔼 := 𝔼) P I r) (k : ℕ) (hk : k < (kindsAt P r).length)
    (d : WCoin 𝔽 𝔼) :
    (dec P I r w).getD k d = decodeCoin I ((kindsAt P r)[k]) (w (coord r k hk)).val := by
  have hk' : k < (Mods (𝔼 := 𝔼) P I r).length := by rw [len_mods]; exact hk
  have h1 : k < (dec P I r w).length := by
    simp only [dec, decodeCoins, encC, List.length_zipWith, List.length_ofFn]
    exact lt_min hk hk'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  simp [dec, decodeCoins, encC, coord]

/-- The bijection between a raw coin and an element of `𝔼`. -/
noncomputable def eqE (r : Fin 4) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.E) :
    Fin ((Mods (𝔼 := 𝔼) P I r).get (coord r k hk) - 1 + 1) ≃ 𝔼 :=
  (finCongr (by
    rw [mods_get, hK]
    have : 0 < Fintype.card 𝔼 := Fintype.card_pos
    simp only [modulusOf]; omega)).trans (Fintype.equivFin 𝔼).symm

noncomputable def eqA (r : Fin 4) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.A) (hA : I.A.Nonempty) :
    Fin ((Mods (𝔼 := 𝔼) P I r).get (coord r k hk) - 1 + 1) ≃ I.A :=
  (finCongr (by
    rw [mods_get, hK]
    have : 0 < I.A.card := Finset.card_pos.2 hA
    simp only [modulusOf]; omega)).trans I.A.equivFin.symm

noncomputable def eqU (r : Fin 4) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.U) :
    Fin ((Mods (𝔼 := 𝔼) P I r).get (coord r k hk) - 1 + 1) ≃ 𝔽ˣ :=
  (finCongr (by
    rw [mods_get, hK]
    have : 0 < Fintype.card 𝔽ˣ := Fintype.card_pos
    simp only [modulusOf]; omega)).trans (Fintype.equivFin 𝔽ˣ).symm

theorem ce_dec (r : Fin 4) (w : Cw (𝔼 := 𝔼) P I r) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.E) :
    ce (dec P I r w) k = eqE r k hk hK (w (coord r k hk)) := by
  unfold ce
  rw [dec_getD r w k hk, hK]
  have h : (w (coord r k hk)).val < Fintype.card 𝔼 := by
    have h1 := (w (coord r k hk)).isLt
    have h2 : (Mods (𝔼 := 𝔼) P I r).get (coord r k hk) = Fintype.card 𝔼 := by
      rw [mods_get, hK]; rfl
    have : 0 < Fintype.card 𝔼 := Fintype.card_pos
    omega
  simp only [decodeCoin, dif_pos h]
  rfl

theorem cf_dec_A (r : Fin 4) (w : Cw (𝔼 := 𝔼) P I r) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.A) (hA : I.A.Nonempty) :
    cf (dec P I r w) k = ((eqA r k hk hK hA (w (coord r k hk)) : I.A) : 𝔽) := by
  unfold cf
  rw [dec_getD r w k hk, hK]
  have h : (w (coord r k hk)).val < I.A.card := by
    have h1 := (w (coord r k hk)).isLt
    have h2 : (Mods (𝔼 := 𝔼) P I r).get (coord r k hk) = I.A.card := by
      rw [mods_get, hK]; rfl
    have : 0 < I.A.card := Finset.card_pos.2 hA
    omega
  simp only [decodeCoin, dif_pos h]
  rfl

theorem cf_dec_U (r : Fin 4) (w : Cw (𝔼 := 𝔼) P I r) (k : ℕ) (hk : k < (kindsAt P r).length)
    (hK : (kindsAt P r)[k] = CoinKind.U) :
    cf (dec P I r w) k = ((eqU r k hk hK (w (coord r k hk)) : 𝔽ˣ) : 𝔽) := by
  unfold cf
  rw [dec_getD r w k hk, hK]
  have h : (w (coord r k hk)).val < Fintype.card 𝔽ˣ := by
    have h1 := (w (coord r k hk)).isLt
    have h2 : (Mods (𝔼 := 𝔼) P I r).get (coord r k hk) = Fintype.card 𝔽ˣ := by
      rw [mods_get, hK]; rfl
    have : 0 < Fintype.card 𝔽ˣ := Fintype.card_pos
    omega
  simp only [decodeCoin, dif_pos h]
  rfl

end Coins

/-! ## The layout of the round-0 coins -/

theorem getElem?_flatMap_const {α β : Type} (B : List β) :
    ∀ (l : List α) (q s : ℕ), q < l.length → s < B.length →
      (l.flatMap fun _ => B)[q * B.length + s]? = B[s]? := by
  intro l
  induction l with
  | nil => intro q s hq; simp at hq
  | cons a l ih =>
    intro q s hq hs
    rw [List.flatMap_cons]
    cases q with
    | zero => rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hs]
    | succ q =>
      rw [List.getElem?_append_right (by rw [Nat.succ_mul]; omega)]
      have : (q + 1) * B.length + s - B.length = q * B.length + s := by
        rw [Nat.succ_mul]; omega
      rw [this]
      exact ih q s (by simpa using hq) hs

section Kinds

variable (P : Params)

/-- The block length of one label. -/
abbrev blk : ℕ := 2 * (dlt P + 1) + P.n

theorem kinds0_eq : kindsAt P 0 =
    List.replicate (offPad P + P.n * P.h) CoinKind.E ++
      (allLabels P.n P.t).flatMap fun _ =>
        List.replicate (2 * (dlt P + 1)) CoinKind.E ++ List.replicate P.n CoinKind.A := by
  rw [List.replicate_add]
  rfl

theorem len_kinds0 : (kindsAt P 0).length =
    offPad P + P.n * P.h + (allLabels P.n P.t).length * blk P := by
  rw [kinds0_eq]
  simp [List.length_flatMap, List.map_const', blk]

variable {P}

theorem kinds0_low (k : ℕ) (hk : k < offPad P + P.n * P.h) :
    ∃ h : k < (kindsAt P 0).length, (kindsAt P 0)[k] = CoinKind.E := by
  have h : k < (kindsAt P 0).length := by rw [len_kinds0]; omega
  refine ⟨h, ?_⟩
  have : (kindsAt P 0)[k]? = some CoinKind.E := by
    rw [kinds0_eq, List.getElem?_append_left (by simpa using hk),
      List.getElem?_replicate, if_pos hk]
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

theorem kinds0_ic (L : Label P.n P.t) (s : ℕ) (hs : s < blk P) :
    ∃ h : offIC P L + s < (kindsAt P 0).length,
      (kindsAt P 0)[offIC P L + s] = if s < 2 * (dlt P + 1) then CoinKind.E else CoinKind.A := by
  have hq := labelIdx_lt L
  have h : offIC P L + s < (kindsAt P 0).length := by
    rw [len_kinds0]
    have : (labelIdx L + 1) * blk P ≤ (allLabels P.n P.t).length * blk P :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at this
    unfold offIC
    change offPad P + P.n * P.h + labelIdx L * blk P + s < _
    omega
  refine ⟨h, ?_⟩
  have : (kindsAt P 0)[offIC P L + s]? =
      some (if s < 2 * (dlt P + 1) then CoinKind.E else CoinKind.A) := by
    have hB : (List.replicate (2 * (dlt P + 1)) CoinKind.E
        ++ List.replicate P.n CoinKind.A).length = blk P := by simp [blk]
    rw [kinds0_eq, List.getElem?_append_right (by
      simp only [List.length_replicate, offIC]; omega)]
    have e : offIC P L + s - (List.replicate (offPad P + P.n * P.h) CoinKind.E).length
        = labelIdx L * blk P + s := by
      simp only [List.length_replicate, offIC, blk]; omega
    rw [e, ← hB, getElem?_flatMap_const _ _ _ _ hq (by rw [hB]; exact hs)]
    split_ifs with h2
    · rw [List.getElem?_append_left (by simpa using h2), List.getElem?_replicate, if_pos h2]
    · rw [List.getElem?_append_right (by simpa using h2), List.getElem?_replicate, if_pos]
      simp only [List.length_replicate]
      unfold blk at hs
      omega
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

theorem kinds1 (k : ℕ) (hk : k < (allLabels P.n P.t).length) :
    ∃ h : k < (kindsAt P 1).length, (kindsAt P 1)[k] = CoinKind.U := by
  have e : kindsAt P 1 = List.replicate (allLabels P.n P.t).length CoinKind.U := rfl
  have h : k < (kindsAt P 1).length := by rw [e]; simpa using hk
  refine ⟨h, ?_⟩
  simp [e]

end Kinds

/-! ## Message sizes -/

theorem vs_ofList (l : List (MVal 𝔼)) :
    valSize (MVal.ofList l) = 1 + (l.map fun a => 1 + valSize a).sum := by
  induction l with
  | nil => simp [MVal.ofList, valSize, MVal.ints, MVal.flds]
  | cons a l ih =>
    have : valSize (MVal.ofList (a :: l)) = 1 + valSize a + valSize (MVal.ofList l) := by
      simp [MVal.ofList, valSize, MVal.ints, MVal.flds]; omega
    rw [this, ih, List.map_cons, List.sum_cons]
    omega

theorem sum_map_le {α : Type} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ a ∈ l, f a ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  have := List.sum_le_card_nsmul (l.map f) b (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa using this

theorem vs_layList {α : Type} (f : α → MVal 𝔼) (l : List α) (b : ℕ)
    (h : ∀ a ∈ l, valSize (f a) ≤ b) : valSize (layList f l) ≤ 1 + l.length * (1 + b) := by
  unfold layList
  rw [vs_ofList, List.map_map]
  have := sum_map_le l ((fun a => 1 + valSize a) ∘ f) (1 + b) (fun a ha => by
    simp only [Function.comp]; have := h a ha; omega)
  omega

theorem vs_fld (x : 𝔼) : valSize (MVal.fld x) = 2 := rfl

theorem vs_nat (k : ℕ) : valSize (layNat k : MVal 𝔼) = 2 := rfl

theorem vs_bool (b : Bool) : valSize (layBool b : MVal 𝔼) = 2 := rfl

theorem vs_fl (l : List 𝔼) : valSize (layFl l) ≤ 1 + l.length * 3 :=
  vs_layList MVal.fld l 2 (fun _ _ => le_rfl)

theorem vs_code (L : LCode) : valSize (layCode L : MVal 𝔼) = 10 := by
  unfold layCode
  rw [vs_ofList]
  simp [vs_nat]

/-- A bound on the lengths of the field lists of an item. -/
def Small (B : ℕ) : Item 𝔽 𝔼 → Prop
  | .pair _ F G => F.length ≤ B ∧ G.length ≤ B
  | .key _ _ => True
  | .cp _ _ T => T.length ≤ B
  | .inv _ => True
  | .phi _ _ => True
  | .a _ v => v.length ≤ B
  | .b _ v => v.length ≤ B
  | .aD _ _ v => v.length ≤ B
  | .bD _ _ v => v.length ≤ B
  | .fin _ r => ∀ v, r = some v → v.length ≤ B
  | .U s => s.length ≤ B
  | .u _ rows => rows.length ≤ B ∧ ∀ r ∈ rows, r.length ≤ B
  | .cand _ x Q => x.length ≤ B ∧ Q.length ≤ B
  | .badCand _ => True
  | .vk k => k.length ≤ 6 * B ^ 2
  | .fallback x => x.length ≤ B

theorem vs_item (B : ℕ) (hB : 2 ≤ B) (it : Item 𝔽 𝔼) (h : Small B it) :
    valSize (layItem it) ≤ 50 * B ^ 2 := by
  have hB2 : 2 * B ≤ B ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hB
  have h4 : 4 ≤ B ^ 2 := by omega
  cases it with
  | pair L F G =>
    obtain ⟨h1, h2⟩ := h
    have a := vs_fl F
    have b := vs_fl G
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code]
    omega
  | key L k =>
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code, vs_fld]
    omega
  | cp L d T =>
    have a := vs_fl T
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code, vs_fld]
    omega
  | inv b =>
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_bool]
    omega
  | phi j b =>
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_bool]
    omega
  | a j v =>
    have a := vs_fl v
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | b j v =>
    have a := vs_fl v
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | aD i j v =>
    have a := vs_fl v
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | bD i j v =>
    have a := vs_fl v
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | fin L r =>
    have a : valSize (layOpt layFl r : MVal 𝔼) ≤ 4 + B * 3 := by
      cases r with
      | none => simp [layOpt, valSize, MVal.ints, MVal.flds]; omega
      | some v =>
        have e : valSize (layOpt layFl (some v) : MVal 𝔼) = 3 + valSize (layFl v) := by
          simp [layOpt, valSize, MVal.ints, MVal.flds]; omega
        have := vs_fl v
        have := h v rfl
        omega
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code]
    omega
  | U s =>
    have a := vs_layList (layNat : ℕ → MVal 𝔼) s 2 (fun _ _ => le_rfl)
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | u i rows =>
    obtain ⟨h1, h2⟩ := h
    have a := vs_layList (layFl : List 𝔼 → MVal 𝔼) rows (1 + B * 3) (fun r hr => by
      have := vs_fl r; have := h2 r hr; omega)
    have b : rows.length * (1 + (1 + B * 3)) ≤ B * (2 + B * 3) := by
      refine Nat.mul_le_mul h1 (by omega)
    have c : B * (2 + B * 3) = 2 * B + 3 * B ^ 2 := by ring
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | cand L x Q =>
    obtain ⟨h1, h2⟩ := h
    have a := vs_fl x
    have b := vs_fl Q
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code]
    omega
  | badCand L =>
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      vs_nat, vs_code]
    omega
  | vk k =>
    have a := vs_fl k
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega
  | fallback x =>
    have a := vs_fl x
    simp only [Small] at h
    simp only [layItem, vs_ofList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vs_nat]
    omega

theorem vs_msg (N : ℕ) (hN : 2 ≤ N) (m : WMsg 𝔽 𝔼) (h : ∀ it ∈ m, Small N it)
    (hl : m.length ≤ 9 * N ^ 2) : valSize (layWMsg m) ≤ 1000 * N ^ 4 := by
  have a := vs_layList (layItem (𝔽 := 𝔽) (𝔼 := 𝔼)) m (50 * N ^ 2)
    (fun it hit => vs_item N hN it (h it hit))
  unfold layWMsg
  have h4 : 4 ≤ N ^ 2 := by
    have := Nat.mul_le_mul hN hN
    rw [pow_two]; omega
  have b : m.length * (1 + 50 * N ^ 2) ≤ (9 * N ^ 2) * (51 * N ^ 2) :=
    Nat.mul_le_mul hl (by omega)
  have c : (9 * N ^ 2) * (51 * N ^ 2) = 459 * N ^ 4 := by ring
  have d : N ^ 4 = N ^ 2 * N ^ 2 := by ring
  have e : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! The execution as a function of coins and adversary choices; view congruences. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-! ## View congruences -/

section Congr

variable (P : Params) (c : WSSCfg 𝔽 P)

/-- Same input, round-0 coins and round-0 private inbox. -/
structure Base (v v' : WView 𝔽 𝔼) : Prop where
  input : v.input = v'.input
  coins0 : v.coinsAt 0 = v'.coinsAt 0
  priv0 : ∀ j, v.privFrom 0 j = v'.privFrom 0 j

variable {P c} {v v' : WView 𝔽 𝔼}

theorem bmat_congr (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    bmat P v = bmat P v' := by
  funext k l r
  simp only [bmat, sVec, hi, h0]

theorem gamma_congr (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    gamma P c v = gamma P c v' := by
  funext i l r
  simp only [gamma, bmat_congr (P := P) hi h0]

theorem bval_congr (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    bval P c v = bval P c v' := by
  funext i j r
  simp only [bval, bmat_congr (P := P) hi h0]

theorem pad_congr (h0 : v.coinsAt 0 = v'.coinsAt 0) : pad P v = pad P v' := by
  funext j r
  simp only [pad, h0]

theorem icMsg_congr (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    icMsg P c v = icMsg P c v' := by
  funext L
  cases L <;> simp only [icMsg, gamma_congr (P := P) (c := c) hi h0,
    bval_congr (P := P) (c := c) hi h0, pad_congr (P := P) h0]

theorem icF_congr (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    icF P c v = icF P c v' := by
  funext L
  unfold icF
  simp only [h0, icMsg_congr (P := P) (c := c) hi h0]

theorem icG_congr (h0 : v.coinsAt 0 = v'.coinsAt 0) : icG P v = icG P v' := by
  funext L
  unfold icG
  simp only [h0]

theorem sVec_congr (hi : v.input = v'.input) : sVec P v = sVec P v' := by
  funext r; simp only [sVec, hi]

theorem heldPair_congr (h : Base v v') : heldPair P v = heldPair P v' := by
  funext L
  unfold heldPair
  rw [h.priv0]

theorem xv_congr (h : Base v v') : xv P c v = xv P c v' := by
  funext L
  simp only [xv, heldPair_congr (P := P) h]

theorem storedKey_congr (h : Base v v') : storedKey P c v = storedKey P c v' := by
  funext L
  unfold storedKey
  rw [h.priv0]

theorem allW_congr (h : Base v v') : allW P c v = allW P c v' := by
  funext i
  simp only [allW, xv_congr (P := P) (c := c) h]

theorem gRow_congr (h : Base v v') : gRow P c v = gRow P c v' := by
  funext i
  simp only [gRow, allW_congr (P := P) (c := c) h, xv_congr (P := P) (c := c) h]

theorem invFlag_congr (h : Base v v') : invFlag P c v = invFlag P c v' := by
  funext i
  simp only [invFlag, allW_congr (P := P) (c := c) h, xv_congr (P := P) (c := c) h,
    gRow_congr (P := P) (c := c) h]

theorem inPad_congr (h : Base v v') : inPad P c v = inPad P c v' := by
  funext i j
  simp only [inPad, xv_congr (P := P) (c := c) h]

theorem phiFlag_congr (h : Base v v') : phiFlag P c v = phiFlag P c v' := by
  funext i j
  simp only [phiFlag, inPad_congr (P := P) (c := c) h]

theorem candItem_congr (h : Base v v') : candItem P c v = candItem P c v' := by
  funext L
  simp only [candItem, heldPair_congr (P := P) h]

theorem vkVec_congr (h : Base v v') : vkVec P c v = vkVec P c v' := by
  funext idx
  simp only [vkVec, storedKey_congr (P := P) (c := c) h]

theorem r1Bc_congr (h : Base v v') (h1 : v.coinsAt 1 = v'.coinsAt 1) (i : Fin P.n) :
    r1Bc P c v i = r1Bc P c v' i := by
  simp only [r1Bc, heldPair_congr (P := P) h, h1, invFlag_congr (P := P) (c := c) h,
    phiFlag_congr (P := P) (c := c) h, gRow_congr (P := P) (c := c) h,
    pad_congr (P := P) h.coins0, inPad_congr (P := P) (c := c) h,
    xv_congr (P := P) (c := c) h, bval_congr (P := P) (c := c) h.input h.coins0]

/-- The transcript fields read from the round-1 broadcasts agree. -/
structure Tr1 (P : Params) (v v' : WView 𝔽 𝔼) : Prop where
  inv : (transcript P v).inv = (transcript P v').inv
  phi : (transcript P v).phi = (transcript P v').phi
  a : (transcript P v).a = (transcript P v').a
  b : (transcript P v).b = (transcript P v').b
  aD : (transcript P v).aD = (transcript P v').aD
  bD : (transcript P v).bD = (transcript P v').bD
  cp : (transcript P v).cp = (transcript P v').cp

theorem tr1_of_bc (P : Params) {v v' : WView 𝔽 𝔼} (h : ∀ j, v.bcFrom 1 j = v'.bcFrom 1 j) : Tr1 P v v' := by
  constructor <;> simp only [transcript, h]

theorem disp_congr (h : Tr1 P v v') (i j : Fin P.n) :
    disp c.wss (transcript P v) i j = disp c.wss (transcript P v') i j := by
  unfold disp bn
  rw [h.phi, h.a, h.b, h.aD, h.bD]

theorem eta_congr (h : Tr1 P v v') (i : Fin P.n) :
    eta c.wss (transcript P v) i = eta c.wss (transcript P v') i := by
  unfold eta
  rw [h.inv, h.a, h.aD]

theorem chat_congr (h : Tr1 P v v') (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0)
    (L : Label P.n P.t) : chat P c v L = chat P c v' L := by
  unfold chat
  rw [h.cp, icMsg_congr (P := P) (c := c) hi h0, icF_congr (P := P) (c := c) hi h0,
    icG_congr (P := P) h0]

theorem Uplan_congr (h : Tr1 P v v') (hi : v.input = v'.input) (h0 : v.coinsAt 0 = v'.coinsAt 0) :
    Uplan P c v = Uplan P c v' := by
  unfold Uplan
  refine Finset.filter_congr fun k _ => ?_
  simp only [eta_congr h, chat_congr (c := c) h hi h0]

theorem r2Bc_congr (h : Base v v') (hb : ∀ j, v.bcFrom 1 j = v'.bcFrom 1 j) (i : Fin P.n) :
    r2Bc P c v i = r2Bc P c v' i := by
  have ht := tr1_of_bc P hb
  have e1 : chat P c v = chat P c v' := funext fun L => chat_congr ht h.input h.coins0 L
  have e2 : disp c.wss (transcript P v) = disp c.wss (transcript P v') :=
    funext fun a => funext fun b => disp_congr ht a b
  simp only [r2Bc, e1, e2, Uplan_congr (P := P) (c := c) ht h.input h.coins0,
    icMsg_congr (P := P) (c := c) h.input h.coins0, gamma_congr (P := P) (c := c) h.input h.coins0,
    candItem_congr (P := P) (c := c) h]

theorem openingOf_congr (h : Base v v') (hb : (transcript P v).rep = (transcript P v').rep)
    (w : Fin P.n) : openingOf P c v w = openingOf P c v' w := by
  simp only [openingOf, hb, candItem_congr (P := P) (c := c) h,
    phiFlag_congr (P := P) (c := c) h, sVec_congr (P := P) h.input]

end Congr

/-! ## The execution -/

section Exec

variable (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (C : Finset (Fin P.n))

noncomputable abbrev Pr : Protocol (WMsg 𝔽 𝔼) (WView 𝔽 𝔼) 𝔼 := wssProtocol cfg

/-- The coins and adversary choices of a run. -/
structure Run where
  x : Fin P.h → 𝔼
  w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0
  ch0 : AdvChoice P (WMsg 𝔽 𝔼)
  w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1
  ch1 : AdvChoice P (WMsg 𝔽 𝔼)
  ch2 : AdvChoice P (WMsg 𝔽 𝔼)
  ch3 : AdvChoice P (WMsg 𝔽 𝔼)

noncomputable def raw {r : Fin 4} {I : ICParams 𝔽} (w : Fin P.n → Cw (𝔼 := 𝔼) P I r) : Fin P.n → List ℕ :=
  fun i => encC (w i)

def noc : Fin P.n → List ℕ := fun _ => []

noncomputable def obsOf (r : Fin 4) (st : Fin P.n → WView 𝔽 𝔼) (cs : Fin P.n → List ℕ) :
    AdvObs P (WMsg 𝔽 𝔼) :=
  (fun i j => if i ∉ C ∧ j ∈ C then
      some (((Pr cfg).send P i r (st i) (cs i)).1 j) else none,
   fun i => if i ∉ C then some ((Pr (𝔼 := 𝔼) cfg).send P i r (st i) (cs i)).2 else none)

noncomputable def rrOf (r : Fin 4) (st : Fin P.n → WView 𝔽 𝔼) (cs : Fin P.n → List ℕ)
    (ch : AdvChoice P (WMsg 𝔽 𝔼)) : RoundRec P (WMsg 𝔽 𝔼) :=
  ⟨cs,
    fun i j => capped (Pr cfg) P
      (if i ∈ C then ch.1 i j else some (((Pr cfg).send P i r (st i) (cs i)).1 j)),
    fun i => capped (Pr (𝔼 := 𝔼) cfg) P
      (if i ∈ C then ch.2 i else some ((Pr (𝔼 := 𝔼) cfg).send P i r (st i) (cs i)).2),
    fun i => ((Pr cfg).send P i r (st i) (cs i)).1,
    fun i => ((Pr cfg).send P i r (st i) (cs i)).2⟩

theorem runRound_eq (r : Fin 4) (st : Fin P.n → WView 𝔽 𝔼) {τ : Type}
    (adv : AdvObs P (WMsg 𝔽 𝔼) → PMF (AdvChoice P (WMsg 𝔽 𝔼) × τ)) :
    runRound (Pr cfg) P C r st adv =
      (pmfPi P.n fun i => coinPMF ((Pr (𝔼 := 𝔼) cfg).coins P i r (st i))).bind fun cs =>
        (adv (obsOf cfg P C r st cs)).map fun p => (rrOf cfg P C r st cs p.1, p.2) := rfl

theorem coins_typed (r : Fin 4) (st : Fin P.n → WView 𝔽 𝔼) :
    (pmfPi P.n fun i => coinPMF ((Pr (𝔼 := 𝔼) cfg).coins P i r (st i))) =
      (PMF.uniformOfFintype (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic r)).map (raw P) := by
  have h : (fun i => coinPMF ((Pr (𝔼 := 𝔼) cfg).coins P i r (st i))) =
      fun _ : Fin P.n => (PMF.uniformOfFintype (Cw (𝔼 := 𝔼) P (cfg P).ic r)).map encC := by
    funext i
    exact coinPMF_eq _
  rw [h]
  exact pmfPi_uniform P.n (fun _ => Cw (𝔼 := 𝔼) P (cfg P).ic r) (fun _ => encC)

theorem pmfPi_pure {α : Type} (a : α) : ∀ n, pmfPi n (fun _ => PMF.pure a) = PMF.pure (fun _ => a) := by
  intro n
  induction n with
  | zero =>
    simp only [pmfPi]
    congr 1
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [pmfPi, ih, PMF.pure_bind, PMF.pure_map]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem coins_none (r : Fin 4) (hr : 2 ≤ r.val) (st : Fin P.n → WView 𝔽 𝔼) :
    (pmfPi P.n fun i => coinPMF ((Pr (𝔼 := 𝔼) cfg).coins P i r (st i))) =
      PMF.pure (noc P) := by
  have e : kindsAt P r = [] := by
    unfold kindsAt
    rw [if_neg (by omega), if_neg (by omega)]
  have h : (fun i => coinPMF ((Pr (𝔼 := 𝔼) cfg).coins P i r (st i))) =
      fun _ : Fin P.n => PMF.pure [] := by
    funext i
    change coinPMF ((kindsAt P r).map _) = _
    rw [e]; rfl
  rw [h, pmfPi_pure]
  rfl

variable {cfg P}

def inp (R : Run (𝔼 := 𝔼) cfg P) : Fin P.n → Option (Fin P.h → 𝔼) :=
  fun i => if i = P.dealer then some R.x else none

noncomputable def S0 (R : Run (𝔼 := 𝔼) cfg P) : Fin P.n → WView 𝔽 𝔼 :=
  fun i => (Pr (𝔼 := 𝔼) cfg).init P i (inp R i)

noncomputable def T0 (R : Run (𝔼 := 𝔼) cfg P) := rrOf cfg P C 0 (S0 R) (raw P R.w0) R.ch0
noncomputable def S1 (R : Run (𝔼 := 𝔼) cfg P) := nextStates (Pr cfg) P 0 (S0 R) (T0 C R)
noncomputable def T1 (R : Run (𝔼 := 𝔼) cfg P) := rrOf cfg P C 1 (S1 C R) (raw P R.w1) R.ch1
noncomputable def S2 (R : Run (𝔼 := 𝔼) cfg P) := nextStates (Pr cfg) P 1 (S1 C R) (T1 C R)
noncomputable def T2 (R : Run (𝔼 := 𝔼) cfg P) := rrOf cfg P C 2 (S2 C R) (noc P) R.ch2
noncomputable def S3 (R : Run (𝔼 := 𝔼) cfg P) := nextStates (Pr cfg) P 2 (S2 C R) (T2 C R)
noncomputable def T3 (R : Run (𝔼 := 𝔼) cfg P) := rrOf cfg P C 3 (S3 C R) (noc P) R.ch3
noncomputable def S4 (R : Run (𝔼 := 𝔼) cfg P) := nextStates (Pr cfg) P 3 (S3 C R) (T3 C R)

noncomputable def shareOf {σ : Type} (R : Run (𝔼 := 𝔼) cfg P) (s : σ) :
    ShareOutcome P (WMsg 𝔽 𝔼) (WView 𝔽 𝔼) 𝔼 σ :=
  ⟨inp R, ![T0 C R, T1 C R, T2 C R], ![S0 R, S1 C R, S2 C R, S3 C R], s⟩

noncomputable def outcomeOf {σ : Type} (R : Run (𝔼 := 𝔼) cfg P) (s : σ) :
    Outcome P (WMsg 𝔽 𝔼) (WView 𝔽 𝔼) 𝔼 σ :=
  ⟨shareOf C R s, T3 C R, S4 C R, fun i => (Pr (𝔼 := 𝔼) cfg).output P i (S4 C R i)⟩

variable (cfg P)

noncomputable abbrev U0 : PMF (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) := PMF.uniformOfFintype _
noncomputable abbrev U1 : PMF (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) := PMF.uniformOfFintype _

/-- A run with default entries in the not-yet-chosen places. -/
def mkR (x : Fin P.h → 𝔼) (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0)
    (ch0 : AdvChoice P (WMsg 𝔽 𝔼)) (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1)
    (ch1 ch2 ch3 : AdvChoice P (WMsg 𝔽 𝔼)) : Run (𝔼 := 𝔼) cfg P :=
  ⟨x, w0, ch0, w1, ch1, ch2, ch3⟩

def ach : AdvChoice P (WMsg 𝔽 𝔼) := (fun _ _ => none, fun _ => none)


/-- Everything after the round-0 and round-1 coins. -/
noncomputable def shareTail (x : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) (s0 : A.σ)
    (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    PMF (Run (𝔼 := 𝔼) cfg P × A.σ) :=
  let R0 : Run (𝔼 := 𝔼) cfg P := mkR cfg P x w0 (ach P) w1 (ach P) (ach P) (ach P)
  (A.step 0 s0 (obsOf cfg P C 0 (S0 R0) (raw P w0))).bind fun p0 =>
  let R1 : Run (𝔼 := 𝔼) cfg P := mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)
  (A.step 1 p0.2 (obsOf cfg P C 1 (S1 C R1) (raw P w1))).bind fun p1 =>
  let R2 : Run (𝔼 := 𝔼) cfg P := mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P)
  (A.step 2 p1.2 (obsOf cfg P C 2 (S2 C R2) (noc P))).map fun p2 =>
  (mkR cfg P x w0 p0.1 w1 p1.1 p2.1 (ach P), p2.2)

theorem shareExec_eq (x : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) :
    shareExec (Pr cfg) P C x A =
      (A.init (if P.dealer ∈ C then some x else none)).bind fun s0 =>
        (U0 cfg P).bind fun w0 => (U1 cfg P).bind fun w1 =>
          (shareTail cfg P C x A s0 w0 w1).map fun q => shareOf C q.1 q.2 := by
  dsimp only [shareExec]
  refine congrArg _ (funext fun s0 => ?_)
  simp only [runRound_eq, coins_typed cfg P 0, coins_typed cfg P 1,
    coins_none cfg P 2 (by decide), PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.map_comp, Function.comp_def, shareTail]
  refine congrArg _ (funext fun w0 => ?_)
  refine (PMF.bind_comm _ (U1 cfg P) _).trans ?_
  rfl

/-- The reconstruction round after a sharing run. -/
noncomputable def recTail {σ : Type} (B : σ → AdvObs P (WMsg 𝔽 𝔼) → PMF (AdvChoice P (WMsg 𝔽 𝔼)))
    (q : Run (𝔼 := 𝔼) cfg P × σ) : PMF (Run (𝔼 := 𝔼) cfg P × σ) :=
  (B q.2 (obsOf cfg P C 3 (S3 C q.1) (noc P))).map fun ch3 => ({ q.1 with ch3 := ch3 }, q.2)

noncomputable def fullTail (x : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) (B : RecAdv A)
    (s0 : A.σ) (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0)
    (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) : PMF (Run (𝔼 := 𝔼) cfg P × A.σ) :=
  (shareTail cfg P C x A s0 w0 w1).bind (recTail cfg P C B)

theorem exec_eq (x : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) (B : RecAdv A) :
    exec (Pr cfg) P C x A B =
      (A.init (if P.dealer ∈ C then some x else none)).bind fun s0 =>
        (U0 cfg P).bind fun w0 => (U1 cfg P).bind fun w1 =>
          (fullTail cfg P C x A B s0 w0 w1).map fun q => outcomeOf C q.1 q.2 := by
  unfold exec
  rw [shareExec_eq]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, fullTail, PMF.map_bind]
  refine congrArg _ (funext fun s0 => ?_)
  refine congrArg _ (funext fun w0 => ?_)
  refine congrArg _ (funext fun w1 => ?_)
  refine congrArg _ (funext fun q => ?_)
  simp only [runRound_eq, coins_none cfg P 3 (by decide), PMF.pure_bind, PMF.map_comp,
    Function.comp_def, recTail]
  rfl

end Exec

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Honest messages are delivered. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  rw [List.length_flatMap]
  exact sum_map_le l _ b h

/-! ## Sizes -/

section Sizes

variable (P : Params) (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼)

abbrev NN : ℕ := P.n + P.h + 2

variable {P}

theorem len_coeffList (δ : ℕ) (F : 𝔼[X]) : (coeffList δ F).length = δ + 1 := by
  simp [coeffList]

theorem dlt_le (hv : P.Valid) : dlt P + 1 ≤ NN P := by
  unfold Params.Valid at hv
  unfold dlt NN
  have := P.dealer.pos
  omega

theorem len_labels (hv : P.Valid) : (allLabels P.n P.t).length ≤ 4 * P.n ^ 2 := by
  apply length_allLabels_le
  unfold Params.Valid at hv
  have := P.dealer.pos
  omega

theorem small_candItem (hv : P.Valid) (L : Label P.n P.t) :
    Small (NN P) (candItem P c v L) := by
  unfold candItem
  split
  · refine ⟨?_, ?_⟩
    · rw [List.length_ofFn]; change P.h ≤ NN P; unfold NN; omega
    · rw [len_coeffList]; exact dlt_le hv
  · trivial

theorem small_r0 (hv : P.Valid) (i j : Fin P.n) : ∀ it ∈ r0Priv P c v i j, Small (NN P) it := by
  intro it hit
  unfold r0Priv at hit
  obtain ⟨L, _, h⟩ := List.mem_flatMap.1 hit
  split_ifs at h with h1 h2
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by rw [len_coeffList]; exact dlt_le hv, by rw [len_coeffList]; exact dlt_le hv⟩
    · trivial
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; trivial
  · simp at h

theorem len_r0 (hv : P.Valid) (i j : Fin P.n) : (r0Priv P c v i j).length ≤ 9 * NN P ^ 2 := by
  unfold r0Priv
  refine le_trans (length_flatMap_le _ _ 2 fun L _ => ?_) ?_
  · split_ifs <;> simp
  · have := len_labels hv
    have h2 : P.n ^ 2 ≤ NN P ^ 2 := Nat.pow_le_pow_left (by unfold NN; omega) 2
    omega

theorem small_r1 (hv : P.Valid) (i : Fin P.n) : ∀ it ∈ r1Bc P c v i, Small (NN P) it := by
  have hh : P.h ≤ NN P := by unfold NN; omega
  have vlen : ∀ x : Fin P.h → 𝔼, (List.ofFn x).length ≤ NN P := fun x => by simpa using hh
  intro it hit
  unfold r1Bc at hit
  rcases List.mem_append.1 hit with hit | hit
  · obtain ⟨L, _, h⟩ := List.mem_flatMap.1 hit
    split_ifs at h with h1
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact le_of_eq_of_le (len_coeffList _ _) (dlt_le hv)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact Nat.zero_le _
    · simp at h
  · split_ifs at hit with hD
    · rcases List.mem_cons.1 hit with rfl | hit
      · trivial
      obtain ⟨j, _, h⟩ := List.mem_flatMap.1 hit
      split_ifs at h with h1
      · rcases List.mem_append.1 h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · trivial
          · exact vlen _
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst h; exact vlen _
          · simp at h
      · simp at h
    · obtain ⟨i', _, h⟩ := List.mem_flatMap.1 hit
      obtain ⟨j', _, h⟩ := List.mem_flatMap.1 h
      split_ifs at h with h1
      · rcases List.mem_append.1 h with h | h
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst h; exact vlen _
          · simp at h
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst h; exact vlen _
          · simp at h
      · simp at h

theorem len_r1 (hv : P.Valid) (i : Fin P.n) : (r1Bc P c v i).length ≤ 9 * NN P ^ 2 := by
  have h2 : (P.n + 2) ^ 2 ≤ NN P ^ 2 := Nat.pow_le_pow_left (by unfold NN; omega) 2
  have h3 : (P.n + 2) ^ 2 = P.n ^ 2 + 4 * P.n + 4 := by ring
  have hL := len_labels hv
  unfold r1Bc
  rw [List.length_append]
  have a : ∀ f : Label P.n P.t → List (Item 𝔽 𝔼), (∀ L, (f L).length ≤ 1) →
      ((allLabels P.n P.t).flatMap f).length ≤ 4 * P.n ^ 2 := fun f hf =>
    le_trans (length_flatMap_le _ _ 1 fun L _ => hf L) (by omega)
  refine le_trans (Nat.add_le_add (a _ fun L => ?_)
    (show _ ≤ 2 * P.n ^ 2 + 3 * P.n + 1 from ?_)) (by omega)
  · split_ifs
    · split <;> simp
    · simp
  · split_ifs
    · rw [List.length_cons]
      refine le_trans (Nat.add_le_add_right (length_flatMap_le _ _ 3 fun j _ => ?_) 1) ?_
      · split_ifs
        · rw [List.length_append]
          split <;> simp
        · simp
      · rw [List.length_finRange]; omega
    · refine le_trans (length_flatMap_le _ _ (P.n * 2) fun i' _ => ?_) ?_
      · refine le_trans (length_flatMap_le _ _ 2 fun j' _ => ?_) (by rw [List.length_finRange])
        split_ifs
        · rw [List.length_append]
          exact Nat.add_le_add (show _ ≤ 1 by split <;> simp) (show _ ≤ 1 by split <;> simp)
        · simp
      · rw [List.length_finRange]
        have : P.n * (P.n * 2) = 2 * P.n ^ 2 := by ring
        omega

theorem small_r2 (hv : P.Valid) (i : Fin P.n) : ∀ it ∈ r2Bc P c v i, Small (NN P) it := by
  have hh : P.h ≤ NN P := by unfold NN; omega
  have ht : P.t + 1 ≤ NN P := by
    unfold Params.Valid at hv; unfold NN; have := P.dealer.pos; omega
  intro it hit
  unfold r2Bc at hit
  rcases List.mem_append.1 hit with hit | hit
  · obtain ⟨L, _, h⟩ := List.mem_flatMap.1 hit
    split_ifs at h with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      intro w hw
      cases hw
      simpa using hh
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      intro w hw
      cases hw
    · simp at h
  · split_ifs at hit with hD
    · rcases List.mem_cons.1 hit with rfl | hit
      · change (List.map _ _).length ≤ NN P
        rw [List.length_map]
        change (List.flatMap _ _).length ≤ NN P
        refine le_trans (length_flatMap_le _ _ 1 fun a _ => by simp [pure]) ?_
        refine le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) ?_
        rw [List.length_finRange]; unfold NN; omega
      rcases List.mem_append.1 hit with hit | hit
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 hit
        split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          subst h
          refine ⟨by simpa using hh, fun r hr => ?_⟩
          obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hr
          rw [len_coeffList]; exact ht
        · simp at h
      · obtain ⟨i', _, h⟩ := List.mem_flatMap.1 hit
        obtain ⟨j', _, h⟩ := List.mem_flatMap.1 h
        split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          subst h; exact small_candItem c v hv _
        · simp at h
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.1 hit
      split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact small_candItem c v hv _
      · simp at h

theorem len_r2 (hv : P.Valid) (i : Fin P.n) : (r2Bc P c v i).length ≤ 9 * NN P ^ 2 := by
  have h2 : (P.n + 2) ^ 2 ≤ NN P ^ 2 := Nat.pow_le_pow_left (by unfold NN; omega) 2
  have h3 : (P.n + 2) ^ 2 = P.n ^ 2 + 4 * P.n + 4 := by ring
  have hL := len_labels hv
  unfold r2Bc
  rw [List.length_append]
  have a : ∀ f : Label P.n P.t → List (Item 𝔽 𝔼), (∀ L, (f L).length ≤ 1) →
      ((allLabels P.n P.t).flatMap f).length ≤ 4 * P.n ^ 2 := fun f hf =>
    le_trans (length_flatMap_le _ _ 1 fun L _ => hf L) (by omega)
  refine le_trans (Nat.add_le_add (a _ fun L => ?_)
    (show _ ≤ P.n ^ 2 + 2 * P.n + 1 from ?_)) (by omega)
  · split_ifs <;> simp
  · split_ifs
    · rw [List.length_append, List.length_cons]
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right
        (length_flatMap_le _ _ 1 fun k _ => by split_ifs <;> simp) 1)
        (length_flatMap_le _ _ (P.n * 1) fun i' _ => ?_)) ?_
      · refine le_trans (length_flatMap_le _ _ 1 fun j' _ => by split_ifs <;> simp)
          (by rw [List.length_finRange])
      · rw [List.length_finRange]
        have : P.n * (P.n * 1) = P.n ^ 2 := by ring
        omega
    · refine le_trans (length_flatMap_le _ _ 1 fun j _ => by split_ifs <;> simp) ?_
      rw [List.length_finRange]; omega

theorem small_open (hv : P.Valid) (w : Fin P.n) :
    ∀ it ∈ openingOf P c v w, Small (NN P) it := by
  intro it hit
  unfold openingOf at hit
  split_ifs at hit
  · rcases List.mem_append.1 hit with hit | hit
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hit
      exact small_candItem c v hv _
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.1 hit
      split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact small_candItem c v hv _
      · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    change (List.ofFn _).length ≤ NN P
    rw [List.length_ofFn]; unfold NN; omega

theorem len_open (hv : P.Valid) (w : Fin P.n) : (openingOf P c v w).length ≤ 3 * P.n + 1 := by
  have ht : P.t + 1 ≤ P.n := by
    unfold Params.Valid at hv; have := P.dealer.pos; omega
  unfold openingOf
  split_ifs
  · rw [List.length_append, List.length_map, List.length_finRange]
    have : ((List.finRange P.n).flatMap fun j =>
        if j ≠ P.dealer ∧ j ≠ w ∧ (transcript P v).rep (.R j w) = none ∧
            phiFlag P c v w j = false then
          [candItem P c v (.R j w)] else []).length ≤ P.n :=
      le_trans (length_flatMap_le _ _ 1 fun j _ => by split_ifs <;> simp)
        (by rw [List.length_finRange]; omega)
    omega
  · simp

theorem len_mWS (n : ℕ) : mWS n ≤ 6 * n ^ 2 := by
  unfold mWS
  have : (n - 1) * (n - 2) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two, mul_assoc]
  omega

end Sizes

/-! ## Delivery -/

section Delivery

variable (cfg : (P : Params) → WSSCfg 𝔽 P) {P : Params}

theorem capped_of (hv : P.Valid) (m : WMsg 𝔽 𝔼) (h : ∀ it ∈ m, Small (NN P) it)
    (hl : m.length ≤ 9 * NN P ^ 2) : capped (Pr cfg) P (some m) = some m := by
  have : valSize (layWMsg m) ≤ 1000 * (P.n + P.h + 2) ^ 4 :=
    vs_msg (NN P) (by unfold NN; omega) m h hl
  unfold capped
  simp only [Option.filter_some]
  rw [if_pos]
  simpa [wssProtocol] using this

end Delivery

section Views

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} (C : Finset (Fin P.n))
variable (R : Run (𝔼 := 𝔼) cfg P)

/-- The end-of-sharing state. -/
noncomputable abbrev E (i : Fin P.n) : WView 𝔽 𝔼 := S3 C R i

theorem E_eq (i : Fin P.n) : E C R i =
    ⟨(inp R i).map List.ofFn,
      [dec P (cfg P).ic 0 (R.w0 i), dec P (cfg P).ic 1 (R.w1 i),
        decodeCoins P (cfg P).ic 2 []],
      [List.ofFn fun j => (T0 C R).priv j i, List.ofFn fun j => (T1 C R).priv j i,
        List.ofFn fun j => (T2 C R).priv j i],
      [List.ofFn (T0 C R).bcast, List.ofFn (T1 C R).bcast, List.ofFn (T2 C R).bcast]⟩ := rfl

theorem E_coins0 (i : Fin P.n) : (E C R i).coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i) := rfl

theorem E_coins1 (i : Fin P.n) : (E C R i).coinsAt 1 = dec P (cfg P).ic 1 (R.w1 i) := rfl

theorem E_input (i : Fin P.n) : (E C R i).input = (inp R i).map List.ofFn := rfl

theorem E_priv0 (i j : Fin P.n) : (E C R i).privFrom 0 j = (T0 C R).priv j i := by
  change (List.ofFn fun j => (T0 C R).priv j i).getD j.val none = _
  rw [getD_ofFn _ _ _ j.2]

theorem E_bc1 (i j : Fin P.n) : (E C R i).bcFrom 1 j = (T1 C R).bcast j := by
  change (List.ofFn (T1 C R).bcast).getD j.val none = _
  rw [getD_ofFn _ _ _ j.2]

theorem E_bc2 (i j : Fin P.n) : (E C R i).bcFrom 2 j = (T2 C R).bcast j := by
  change (List.ofFn (T2 C R).bcast).getD j.val none = _
  rw [getD_ofFn _ _ _ j.2]

/-- The view from which party `i` sends in round 0. -/
noncomputable def SV0 (i : Fin P.n) : WView 𝔽 𝔼 :=
  ⟨(inp R i).map List.ofFn, [dec P (cfg P).ic 0 (R.w0 i)], [], []⟩

noncomputable def SV1 (i : Fin P.n) : WView 𝔽 𝔼 :=
  { S1 C R i with coins := (S1 C R i).coins ++ [dec P (cfg P).ic 1 (R.w1 i)] }

noncomputable def SV2 (i : Fin P.n) : WView 𝔽 𝔼 :=
  { S2 C R i with coins := (S2 C R i).coins ++ [decodeCoins P (cfg P).ic 2 []] }

noncomputable def SV3 (i : Fin P.n) : WView 𝔽 𝔼 :=
  { S3 C R i with coins := (S3 C R i).coins ++ [decodeCoins P (cfg P).ic 3 []] }

theorem T0_priv (i j : Fin P.n) : (T0 C R).priv i j = capped (Pr cfg) P
    (if i ∈ C then R.ch0.1 i j else some (r0Priv P (cfg P) (SV0 R i) i j)) := rfl

theorem T1_bc (i : Fin P.n) : (T1 C R).bcast i = capped (Pr cfg) P
    (if i ∈ C then R.ch1.2 i else some (r1Bc P (cfg P) (SV1 C R i) i)) := rfl

theorem T2_bc (i : Fin P.n) : (T2 C R).bcast i = capped (Pr cfg) P
    (if i ∈ C then R.ch2.2 i else some (r2Bc P (cfg P) (SV2 C R i) i)) := rfl

theorem T3_bc (i : Fin P.n) : (T3 C R).bcast i = capped (Pr cfg) P
    (if i ∈ C then R.ch3.2 i else
      some (Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C R i))) ::
        openingOf P (cfg P) (SV3 C R i) i)) := rfl

theorem r0Priv_congr {v v' : WView 𝔽 𝔼} (c : WSSCfg 𝔽 P) (hi : v.input = v'.input)
    (h0 : v.coinsAt 0 = v'.coinsAt 0) (i j : Fin P.n) :
    r0Priv P c v i j = r0Priv P c v' i j := by
  have e : icAlpha P v = icAlpha P v' := by
    funext L w; simp only [icAlpha, h0]
  simp only [r0Priv, icF_congr (P := P) (c := c) hi h0, icG_congr (P := P) h0, e]

theorem base1 (i : Fin P.n) : Base (SV1 C R i) (E C R i) := ⟨rfl, rfl, fun _ => rfl⟩

theorem base2 (i : Fin P.n) : Base (SV2 C R i) (E C R i) := ⟨rfl, rfl, fun _ => rfl⟩

theorem base3 (i : Fin P.n) : Base (SV3 C R i) (E C R i) := ⟨rfl, rfl, fun _ => rfl⟩

theorem priv0_honest (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C) (j : Fin P.n) :
    (T0 C R).priv i j = some (r0Priv P (cfg P) (E C R i) i j) := by
  rw [T0_priv, if_neg hi]
  rw [r0Priv_congr (v := SV0 R i) (v' := E C R i) (cfg P) rfl rfl]
  exact capped_of cfg hv _ (small_r0 _ _ hv _ _) (len_r0 _ _ hv _ _)

theorem bc1_honest (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C) :
    (T1 C R).bcast i = some (r1Bc P (cfg P) (E C R i) i) := by
  rw [T1_bc, if_neg hi, r1Bc_congr (c := cfg P) (v := SV1 C R i) (v' := E C R i) (base1 C R i) rfl]
  exact capped_of cfg hv _ (small_r1 _ _ hv _) (len_r1 _ _ hv _)

theorem bc2_honest (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C) :
    (T2 C R).bcast i = some (r2Bc P (cfg P) (E C R i) i) := by
  rw [T2_bc, if_neg hi,
    r2Bc_congr (c := cfg P) (v := SV2 C R i) (v' := E C R i) (base2 C R i) (fun _ => rfl)]
  exact capped_of cfg hv _ (small_r2 _ _ hv _) (len_r2 _ _ hv _)

theorem bc3_honest (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C) :
    (T3 C R).bcast i = some (Item.vk (List.ofFn (vkVec P (cfg P) (E C R i))) ::
        openingOf P (cfg P) (E C R i) i) := by
  rw [T3_bc, if_neg hi, vkVec_congr (c := cfg P) (base3 C R i),
    openingOf_congr (c := cfg P) (v := SV3 C R i) (v' := E C R i) (base3 C R i) rfl]
  refine capped_of cfg hv _ (fun it hit => ?_) ?_
  · rcases List.mem_cons.1 hit with rfl | hit
    · change (List.ofFn _).length ≤ 6 * NN P ^ 2
      rw [List.length_ofFn]
      exact le_trans (len_mWS _) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by unfold NN; omega) 2))
    · exact small_open _ _ hv _ _ hit
  · have h1 := len_open (cfg P) (E C R i) hv i
    have h2 : (P.n + 2) ^ 2 ≤ NN P ^ 2 := Nat.pow_le_pow_left (by unfold NN; omega) 2
    have h3 : (P.n + 2) ^ 2 = P.n ^ 2 + 4 * P.n + 4 := by ring
    rw [List.length_cons]
    omega

end Views

/-! ## The broadcast-then-decode form -/

section Parse

variable (P : Params) (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼)

theorem openingOf_no_vk (w : Fin P.n) :
    ∀ it ∈ openingOf P c v w, (match it with | .vk _ => false | _ => true) = true := by
  have hc : ∀ L, (match candItem P c v L with | .vk _ => false | _ => true) = true := by
    intro L
    unfold candItem
    rcases heldPair P v L with _ | ⟨F, G⟩ <;> rfl
  intro it hit
  unfold openingOf at hit
  split_ifs at hit
  · rcases List.mem_append.1 hit with hit | hit
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hit
      exact hc _
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.1 hit
      split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact hc _
      · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; rfl

theorem parseOpening_recon (k : List 𝔼) (w : Fin P.n) :
    parseOpening (Item.vk k :: openingOf P c v w) = some (openingOf P c v w) := by
  unfold parseOpening
  rw [List.filter_cons_of_neg (by simp)]
  exact congrArg some (List.filter_eq_self.2 (openingOf_no_vk P c v w))

theorem parseVK_recon (x : Fin (mWS P.n) → 𝔼) (m : WMsg 𝔽 𝔼) :
    parseVK P.n (Item.vk (List.ofFn x) :: m) = some x := by
  unfold parseVK
  rw [List.findSome?_cons]
  exact vecOfList_ofFn x

end Parse

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! What the public sharing data says about honest parties. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-! ## Parsing the honest messages -/

section Msgs

variable (P : Params) (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼)

/-- The checkpoint item(s) of label `L` in `i`'s round-1 broadcast. -/
noncomputable def cpBlock (i : Fin P.n) (L : Label P.n P.t) : WMsg 𝔽 𝔼 :=
  if IsTable P.dealer L ∧ lholder P.dealer L = i then
    (match heldPair P v L with
     | some (F, G) =>
        let d := cf (v.coinsAt 1) (labelIdx L)
        [Item.cp (labelCode L) d (coeffList (dlt P) (C (algebraMap 𝔽 𝔼 d) * F + G))]
     | none => [Item.cp (labelCode L) 0 []])
  else []

noncomputable def rowBlock (i j : Fin P.n) : WMsg 𝔽 𝔼 :=
  if j ≠ P.dealer ∧ j ≠ i then
    [Item.phi j (phiFlag P c v i j),
      Item.a j (List.ofFn (rowEval (gRow P c v i) (c.pt j) + pad P v j))] ++
    (match inPad P c v i j with
     | some r => [Item.b j (List.ofFn (rowEval (gRow P c v i) (c.pt j) + r))]
     | none => [])
  else []

noncomputable def dealBlock (i' j' : Fin P.n) : WMsg 𝔽 𝔼 :=
  if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' then
    (match xv P c v (.Q i' j') with
     | some r => [Item.aD i' j' (List.ofFn (bval P c v i' j' + r))]
     | none => []) ++
    (match xv P c v (.Q j' i') with
     | some r => [Item.bD i' j' (List.ofFn (bval P c v i' j' + r))]
     | none => [])
  else []

noncomputable def r1Rest (i : Fin P.n) : WMsg 𝔽 𝔼 :=
  if i ≠ P.dealer then
    Item.inv (invFlag P c v i) :: (List.finRange P.n).flatMap fun j => rowBlock P c v i j
  else
    (List.finRange P.n).flatMap fun i' => (List.finRange P.n).flatMap fun j' =>
      dealBlock P c v i' j'

theorem r1Bc_eq (i : Fin P.n) : r1Bc P c v i =
    (allLabels P.n P.t).flatMap (cpBlock P v i) ++ r1Rest P c v i := rfl

theorem mem_cpBlock (i : Fin P.n) (L : Label P.n P.t) (it : Item 𝔽 𝔼) (h : it ∈ cpBlock P v i L) :
    ∃ d T, it = Item.cp (labelCode L) d T := by
  unfold cpBlock at h
  split_ifs at h
  · split at h <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact ⟨_, _, h⟩)
  · simp at h

theorem cps_none {β : Type} (i : Fin P.n) (f : Item 𝔽 𝔼 → Option β)
    (hf : ∀ cd d T, f (.cp cd d T) = none) :
    ((allLabels P.n P.t).flatMap (cpBlock P v i)).findSome? f = none := by
  refine findSome?_flatMap_none _ _ _ fun L _ => ?_
  rw [List.findSome?_eq_none_iff]
  intro it hit
  obtain ⟨d, T, rfl⟩ := mem_cpBlock P v i L it hit
  exact hf _ _ _

theorem pick_cp (L : Label P.n P.t) (hL : IsTable P.dealer L) (i : Fin P.n)
    (hi : lholder P.dealer L = i) :
    (r1Bc P c v i).findSome? (fun it => match it with
      | .cp cd d T => if cd = labelCode L then some (d, polyOfList T) else none
      | _ => none) =
    some (match heldPair P v L with
      | some (F, G) => (cf (v.coinsAt 1) (labelIdx L), polyOfList (coeffList (dlt P)
          (C (algebraMap 𝔽 𝔼 (cf (v.coinsAt 1) (labelIdx L))) * F + G)))
      | none => (0, polyOfList [])) := by
  rw [r1Bc_eq, List.findSome?_append,
    findSome?_flatMap_single _ _ _ L (mem_allLabels L) (fun L' _ hne => by
      rw [List.findSome?_eq_none_iff]
      intro it hit
      obtain ⟨d, T, rfl⟩ := mem_cpBlock P v i L' it hit
      exact if_neg fun e => hne (labelCode_inj _ _ e))]
  unfold cpBlock
  rw [if_pos ⟨hL, hi⟩]
  rcases heldPair P v L with _ | ⟨F, G⟩
  · simp
  · simp

theorem mem_rowBlock (i j : Fin P.n) (it : Item 𝔽 𝔼) (h : it ∈ rowBlock P c v i j) :
    (∃ b, it = .phi j b) ∨ (∃ x, it = .a j x) ∨ ∃ x, it = .b j x := by
  unfold rowBlock at h
  split_ifs at h
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr (Or.inl ⟨_, h⟩)
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inr (Or.inr ⟨_, h⟩)
      · simp at h
  · simp at h

theorem pick_inv (i : Fin P.n) (hi : i ≠ P.dealer) :
    (r1Bc P c v i).findSome? (fun it => match it with | .inv b => some b | _ => none) =
      some (invFlag P c v i) := by
  rw [r1Bc_eq, List.findSome?_append, cps_none P v i _ (fun _ _ _ => rfl), Option.none_or]
  unfold r1Rest
  rw [if_pos hi, List.findSome?_cons]

/-- Picking from the row part of a row holder's broadcast. -/
theorem pick_row {β : Type} (i j : Fin P.n) (hi : i ≠ P.dealer) (hj : j ≠ P.dealer) (hij : j ≠ i)
    (f : Item 𝔽 𝔼 → Option β) (hcp : ∀ cd d T, f (.cp cd d T) = none)
    (hinv : ∀ b, f (.inv b) = none)
    (hne : ∀ j' : Fin P.n, j' ≠ j → (∀ b, f (.phi j' b) = none) ∧ (∀ x, f (.a j' x) = none) ∧
      ∀ x, f (.b j' x) = none) :
    (r1Bc P c v i).findSome? f = (rowBlock P c v i j).findSome? f := by
  rw [r1Bc_eq, List.findSome?_append, cps_none P v i _ hcp, Option.none_or]
  unfold r1Rest
  rw [if_pos hi, List.findSome?_cons, hinv]
  refine findSome?_flatMap_single _ _ _ j (List.mem_finRange j) fun j' _ h => ?_
  rw [List.findSome?_eq_none_iff]
  intro it hit
  rcases mem_rowBlock P c v i j' it hit with ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (hne j' h).1 b
  · exact (hne j' h).2.1 x
  · exact (hne j' h).2.2 x

theorem mem_dealBlock (i j : Fin P.n) (it : Item 𝔽 𝔼) (h : it ∈ dealBlock P c v i j) :
    (∃ x, it = .aD i j x) ∨ ∃ x, it = .bD i j x := by
  unfold dealBlock at h
  split_ifs at h
  · rcases List.mem_append.1 h with h | h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inl ⟨_, h⟩
      · simp at h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inr ⟨_, h⟩
      · simp at h
  · simp at h

theorem pick_deal {β : Type} (i j : Fin P.n)
    (f : Item 𝔽 𝔼 → Option β) (hcp : ∀ cd d T, f (.cp cd d T) = none)
    (hne : ∀ i' j' : Fin P.n, ¬ (i' = i ∧ j' = j) → (∀ x, f (.aD i' j' x) = none) ∧
      ∀ x, f (.bD i' j' x) = none) :
    (r1Bc P c v P.dealer).findSome? f = (dealBlock P c v i j).findSome? f := by
  have key : ∀ i' j' : Fin P.n, ¬ (i' = i ∧ j' = j) →
      (dealBlock P c v i' j').findSome? f = none := by
    intro i' j' h
    rw [List.findSome?_eq_none_iff]
    intro it hit
    rcases mem_dealBlock P c v i' j' it hit with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (hne i' j' h).1 x
    · exact (hne i' j' h).2 x
  rw [r1Bc_eq, List.findSome?_append, cps_none P v _ _ hcp, Option.none_or]
  unfold r1Rest
  rw [if_neg (not_not_intro rfl)]
  rw [findSome?_flatMap_single _ _ _ i (List.mem_finRange i) fun i' _ h => ?_]
  · exact findSome?_flatMap_single _ _ _ j (List.mem_finRange j) fun j' _ h =>
      key i j' (fun e => h e.2)
  · exact findSome?_flatMap_none _ _ _ fun j' _ => key i' j' (fun e => h e.1)

/-- The finish item of label `L`. -/
noncomputable def finBlock (i : Fin P.n) (L : Label P.n P.t) : WMsg 𝔽 𝔼 :=
  if IsTable P.dealer L ∧ lsender P.dealer L = i then
    [Item.fin (labelCode L) (if chat P c v L then some (List.ofFn (icMsg P c v L)) else none)]
  else []

noncomputable def uBlock (k : Fin P.n) : WMsg 𝔽 𝔼 :=
  if k ∈ Uplan P c v then
    [Item.u k (List.ofFn fun r : Fin P.h =>
      coeffList P.t ((rowOfCoeffs (fun l => gamma P c v k l) : Fin P.h → 𝔼[X]) r))]
  else []

noncomputable def qBlock (i' j' : Fin P.n) : WMsg 𝔽 𝔼 :=
  if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' ∧ i' ∉ Uplan P c v ∧ j' ∈ Uplan P c v then
    [candItem P c v (.Q i' j')] else []

/-- The condition under which row holder `i` reveals `S_ij`. -/
def revS (i j : Fin P.n) : Prop :=
  j ≠ P.dealer ∧ j ≠ i ∧
    (disp c.wss (transcript P v) i j ∨ chat P c v (.R i j) ∨
      ∃ k, k ≠ P.dealer ∧ k ≠ i ∧ chat P c v (.Q i k))

noncomputable def sBlock (i j : Fin P.n) : WMsg 𝔽 𝔼 :=
  if j ≠ P.dealer ∧ j ≠ i ∧
      (disp c.wss (transcript P v) i j ∨ chat P c v (.R i j) ∨
        ∃ k, k ≠ P.dealer ∧ k ≠ i ∧ chat P c v (.Q i k)) then
    [candItem P c v (.S i j)] else []

theorem sBlock_eq (i j : Fin P.n) :
    sBlock P c v i j = if revS P c v i j then [candItem P c v (.S i j)] else [] := by
  unfold sBlock revS
  split_ifs <;> first | rfl | contradiction

noncomputable def repSet : List ℕ :=
  ((List.finRange P.n).filter fun k => k ∈ Uplan P c v).map fun k => (k : ℕ)

noncomputable def r2Rest (i : Fin P.n) : WMsg 𝔽 𝔼 :=
  if i = P.dealer then
    Item.U (repSet P c v) :: ((List.finRange P.n).flatMap (uBlock P c v)) ++
      ((List.finRange P.n).flatMap fun i' => (List.finRange P.n).flatMap fun j' =>
        qBlock P c v i' j')
  else
    (List.finRange P.n).flatMap fun j => sBlock P c v i j

theorem r2Bc_eq (i : Fin P.n) : r2Bc P c v i =
    (allLabels P.n P.t).flatMap (finBlock P c v i) ++ r2Rest P c v i := rfl

theorem mem_finBlock (i : Fin P.n) (L : Label P.n P.t) (it : Item 𝔽 𝔼)
    (h : it ∈ finBlock P c v i L) : ∃ r, it = Item.fin (labelCode L) r := by
  unfold finBlock at h
  split_ifs at h <;> simp at h <;> exact ⟨_, h⟩

theorem fins_none {β : Type} (i : Fin P.n) (f : Item 𝔽 𝔼 → Option β)
    (hf : ∀ cd r, f (.fin cd r) = none) :
    ((allLabels P.n P.t).flatMap (finBlock P c v i)).findSome? f = none := by
  refine findSome?_flatMap_none _ _ _ fun L _ => ?_
  rw [List.findSome?_eq_none_iff]
  intro it hit
  obtain ⟨r, rfl⟩ := mem_finBlock P c v i L it hit
  exact hf _ _

theorem pick_fin (L : Label P.n P.t) (hL : IsTable P.dealer L) (i : Fin P.n)
    (hi : lsender P.dealer L = i) :
    (r2Bc P c v i).findSome? (fun it => match it with
      | .fin cd r => if cd = labelCode L then some r else none
      | _ => none) =
    some (if chat P c v L then some (List.ofFn (icMsg P c v L)) else none) := by
  rw [r2Bc_eq, List.findSome?_append,
    findSome?_flatMap_single _ _ _ L (mem_allLabels L) (fun L' _ hne => by
      rw [List.findSome?_eq_none_iff]
      intro it hit
      obtain ⟨r, rfl⟩ := mem_finBlock P c v i L' it hit
      exact if_neg fun e => hne (labelCode_inj _ _ e))]
  unfold finBlock
  rw [if_pos ⟨hL, hi⟩]
  simp

theorem candItem_cases (L : Label P.n P.t) :
    (∃ x Q, candItem P c v L = .cand (labelCode L) x Q) ∨
      candItem P c v L = .badCand (labelCode L) := by
  unfold candItem
  rcases heldPair P v L with _ | ⟨F, G⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨_, _, rfl⟩

theorem pick_U :
    (r2Bc P c v P.dealer).findSome? (fun it => match it with | .U s => some s | _ => none) =
      some (repSet P c v) := by
  rw [r2Bc_eq, List.findSome?_append, fins_none P c v _ _ (fun _ _ => rfl), Option.none_or]
  unfold r2Rest
  rw [if_pos rfl, List.findSome?_append, List.findSome?_cons]
  rfl

theorem finsetOf_repSet : finsetOf P.n (repSet P c v) = some (Uplan P c v) := by
  have e : ∀ m, m ∈ repSet P c v ↔ ∃ k : Fin P.n, k ∈ Uplan P c v ∧ (k : ℕ) = m := by
    intro m
    unfold repSet
    simp
    constructor <;> rintro ⟨a, h1, h2⟩ <;> exact ⟨a, h1, h2.symm⟩
  unfold finsetOf
  rw [if_pos]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
    constructor
    · rintro ⟨k, hk, h⟩
      rwa [← Fin.ext h]
    · exact fun h => ⟨i, h, rfl⟩
  · intro m hm
    obtain ⟨k, _, rfl⟩ := (e m).1 hm
    exact k.2

theorem mem_uBlock (k : Fin P.n) (it : Item 𝔽 𝔼) (h : it ∈ uBlock P c v k) :
    ∃ r, it = .u k r := by
  unfold uBlock at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨_, h⟩
  · simp at h

theorem mem_qBlock (i j : Fin P.n) (it : Item 𝔽 𝔼) (h : it ∈ qBlock P c v i j) :
    it = candItem P c v (.Q i j) := by
  unfold qBlock at h
  split_ifs at h
  · simpa using h
  · simp at h

theorem pick_u (k : Fin P.n) :
    (r2Bc P c v P.dealer).findSome? (fun it => match it with
      | .u i' rows => if i' = (k : ℕ) then some rows else none
      | _ => none) =
    if k ∈ Uplan P c v then some (List.ofFn fun r : Fin P.h =>
      coeffList P.t ((rowOfCoeffs (fun l => gamma P c v k l) : Fin P.h → 𝔼[X]) r)) else none := by
  rw [r2Bc_eq, List.findSome?_append, fins_none P c v _ _ (fun _ _ => rfl), Option.none_or]
  unfold r2Rest
  rw [if_pos rfl, List.findSome?_append, List.findSome?_cons]
  simp only
  have hq : ((List.finRange P.n).flatMap fun i' => (List.finRange P.n).flatMap fun j' =>
        qBlock P c v i' j').findSome? (fun it => match it with
      | .u i' rows => if i' = (k : ℕ) then some rows else none
      | _ => none) = none := by
    refine findSome?_flatMap_none _ _ _ fun i' _ => ?_
    refine findSome?_flatMap_none _ _ _ fun j' _ => ?_
    rw [List.findSome?_eq_none_iff]
    intro it hit
    rw [mem_qBlock P c v _ _ it hit]
    rcases candItem_cases P c v (.Q i' j') with ⟨x, Q, e⟩ | e <;> rw [e]
  rw [hq, Option.or_none,
    findSome?_flatMap_single _ _ _ k (List.mem_finRange k) (fun k' _ hne => by
      rw [List.findSome?_eq_none_iff]
      intro it hit
      obtain ⟨r, rfl⟩ := mem_uBlock P c v k' it hit
      exact if_neg fun e => hne (Fin.ext e))]
  unfold uBlock
  split_ifs <;> simp

/-- The candidate of a held label, as the decoder parses it. -/
noncomputable def candVal (L : Label P.n P.t) : Option ((Fin P.h → 𝔼) × 𝔼[X]) :=
  (heldPair P v L).map fun p => (val c.ic p.1, p.1)

theorem heldPair_deg (L : Label P.n P.t) (F G : 𝔼[X]) (h : heldPair P v L = some (F, G)) :
    F.natDegree ≤ dlt P ∧ G.natDegree ≤ dlt P := by
  unfold heldPair at h
  split at h
  · split_ifs at h with hd
    cases h
    exact hd
  · cases h

/-- The decoder's reading of a candidate item. -/
noncomputable def readCand (L : Label P.n P.t) (it : Item 𝔽 𝔼) :
    Option (Option ((Fin P.h → 𝔼) × 𝔼[X])) :=
  match it with
  | .cand cd x Q => if cd = labelCode L then
      some ((vecOfList P.h x).map fun x' => (x', polyOfList Q)) else none
  | .badCand cd => if cd = labelCode L then some none else none
  | _ => none

theorem read_candItem (L : Label P.n P.t) :
    readCand P L (candItem P c v L) = some (candVal P c v L) := by
  unfold candItem candVal
  rcases h : heldPair P v L with _ | ⟨F, G⟩
  · simp [readCand]
  · have hd := (heldPair_deg P v L F G h).1
    have e : vecOfList P.h (List.ofFn (val c.ic F)) = some (val c.ic F) := vecOfList_ofFn _
    simp only [readCand, if_pos, e, polyOfList_coeffList _ _ hd, Option.map_some]

theorem read_candItem_ne (L L' : Label P.n P.t) (h : L' ≠ L) :
    readCand P L (candItem P c v L') = none := by
  have : labelCode L' ≠ labelCode L := fun e => h (labelCode_inj _ _ e)
  rcases candItem_cases P c v L' with ⟨x, Q, e⟩ | e <;> rw [e] <;> exact if_neg this

theorem pick_candQ (i j : Fin P.n) :
    (r2Bc P c v P.dealer).findSome? (readCand P (.Q i j)) =
      if i ≠ P.dealer ∧ j ≠ P.dealer ∧ i ≠ j ∧ i ∉ Uplan P c v ∧ j ∈ Uplan P c v then
        some (candVal P c v (.Q i j)) else none := by
  rw [r2Bc_eq, List.findSome?_append,
    fins_none P c v _ (readCand P (.Q i j)) (fun _ _ => rfl), Option.none_or]
  unfold r2Rest
  rw [if_pos rfl, List.findSome?_append, List.findSome?_cons]
  have hu : ((List.finRange P.n).flatMap (uBlock P c v)).findSome? (readCand P (.Q i j)) = none := by
    refine findSome?_flatMap_none _ _ _ fun k _ => ?_
    rw [List.findSome?_eq_none_iff]
    intro it hit
    obtain ⟨r, rfl⟩ := mem_uBlock P c v k it hit
    rfl
  have e0 : readCand P (.Q i j) (Item.U (repSet P c v) : Item 𝔽 𝔼) = none := rfl
  rw [e0]
  simp only
  rw [hu, Option.none_or]
  have key : ∀ i' j' : Fin P.n, ¬ (i' = i ∧ j' = j) →
      (qBlock P c v i' j').findSome? (readCand P (.Q i j)) = none := by
    intro i' j' h
    rw [List.findSome?_eq_none_iff]
    intro it hit
    rw [mem_qBlock P c v _ _ it hit]
    exact read_candItem_ne P c v _ _ (fun e => h (by injection e with a b; exact ⟨a, b⟩))
  rw [findSome?_flatMap_single _ _ _ i (List.mem_finRange i) fun i' _ h =>
      findSome?_flatMap_none _ _ _ fun j' _ => key i' j' (fun e => h e.1),
    findSome?_flatMap_single _ _ _ j (List.mem_finRange j) fun j' _ h =>
      key i j' (fun e => h e.2)]
  unfold qBlock
  split_ifs
  · rw [List.findSome?_cons, read_candItem]
  · rfl

theorem pick_candS (i j : Fin P.n) (hi : i ≠ P.dealer) :
    (r2Bc P c v i).findSome? (readCand P (.S i j)) =
      if revS P c v i j then some (candVal P c v (.S i j)) else none := by
  rw [r2Bc_eq, List.findSome?_append,
    fins_none P c v _ (readCand P (.S i j)) (fun _ _ => rfl), Option.none_or]
  unfold r2Rest
  rw [if_neg hi, findSome?_flatMap_single _ _ _ j (List.mem_finRange j) (fun j' _ h => by
    rw [List.findSome?_eq_none_iff]
    intro it hit
    rw [sBlock_eq] at hit
    split_ifs at hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rw [hit]
      exact read_candItem_ne P c v _ _ (fun e => h (by injection e))
    · simp at hit)]
  rw [sBlock_eq]
  split_ifs
  · rw [List.findSome?_cons, read_candItem]
  · rfl

/-- The decoder's reading of a LATE candidate item. -/
noncomputable def readLate (L : Label P.n P.t) (it : Item 𝔽 𝔼) :
    Option ((Fin P.h → 𝔼) × 𝔼[X]) :=
  match it with
  | .cand cd x Q => if cd = labelCode L then
      (vecOfList P.h x).map fun x' => (x', polyOfList Q) else none
  | _ => none

theorem late_candItem (L : Label P.n P.t) :
    readLate P L (candItem P c v L) = candVal P c v L := by
  unfold candItem candVal
  rcases h : heldPair P v L with _ | ⟨F, G⟩
  · rfl
  · have hd := (heldPair_deg P v L F G h).1
    have e : vecOfList P.h (List.ofFn (val c.ic F)) = some (val c.ic F) := vecOfList_ofFn _
    simp only [readLate, if_pos, e, polyOfList_coeffList _ _ hd, Option.map_some]

theorem late_candItem_ne (L L' : Label P.n P.t) (h : L' ≠ L) :
    readLate P L (candItem P c v L') = none := by
  have : labelCode L' ≠ labelCode L := fun e => h (labelCode_inj _ _ e)
  rcases candItem_cases P c v L' with ⟨x, Q, e⟩ | e <;> rw [e]
  · exact if_neg this
  · rfl

theorem findSome?_candMap {α : Type} (l : List α) (g : α → Label P.n P.t) (L : Label P.n P.t)
    (x : α) (hx : x ∈ l) (hg : g x = L) (h : ∀ y ∈ l, y ≠ x → g y ≠ L) :
    (l.map fun y => candItem P c v (g y)).findSome? (readLate P L) = candVal P c v L := by
  rcases hc : candVal P c v L with _ | w
  · refine findSome?_map_none _ _ _ fun y hy => ?_
    by_cases e : g y = L
    · rw [e, late_candItem, hc]
    · exact late_candItem_ne P c v _ _ e
  · refine findSome?_map_single _ _ _ x w hx ?_ fun y hy hne => ?_
    · rw [hg, late_candItem, hc]
    · exact late_candItem_ne P c v _ _ (h y hy hne)

theorem pick_lateW (w : Fin P.n) (hw : w ≠ P.dealer) (l : Fin (P.t + 1)) :
    (openingOf P c v w).findSome? (readLate P (.W w l)) = candVal P c v (.W w l) := by
  unfold openingOf
  rw [if_pos hw, List.findSome?_append,
    findSome?_candMap P c v _ (fun l => Label.W w l) _ l (List.mem_finRange l) rfl
      (fun y _ hne e => hne (by injection e))]
  have : ((List.finRange P.n).flatMap fun j =>
      if j ≠ P.dealer ∧ j ≠ w ∧ (transcript P v).rep (.R j w) = none ∧
          phiFlag P c v w j = false then
        [candItem P c v (.R j w)] else []).findSome? (readLate P (.W w l)) = none := by
    refine findSome?_flatMap_none _ _ _ fun j _ => ?_
    split_ifs
    · rw [List.findSome?_cons, late_candItem_ne P c v _ _ (by intro e; cases e)]
      rfl
    · rfl
  rw [this, Option.or_none]

theorem pick_lateR (w j : Fin P.n) (hw : w ≠ P.dealer) (hj : j ≠ P.dealer) (hjw : j ≠ w)
    (hrep : (transcript P v).rep (.R j w) = none) (hphi : phiFlag P c v w j = false) :
    (openingOf P c v w).findSome? (readLate P (.R j w)) = candVal P c v (.R j w) := by
  unfold openingOf
  rw [if_pos hw, List.findSome?_append]
  have : ((List.finRange (P.t + 1)).map fun l => candItem P c v (.W w l)).findSome?
      (readLate P (.R j w)) = none :=
    findSome?_map_none _ _ _ fun l _ => late_candItem_ne P c v _ _ (by intro e; cases e)
  rw [this, Option.none_or,
    findSome?_flatMap_single _ _ _ j (List.mem_finRange j) (fun j' _ h => by
      split_ifs
      · rw [List.findSome?_cons, late_candItem_ne P c v _ _ (by intro e; injection e with a; exact h a)]
        rfl
      · rfl)]
  rw [if_pos ⟨hj, hjw, hrep, hphi⟩, List.findSome?_cons, late_candItem]
  cases candVal P c v (.R j w) <;> rfl

end Msgs

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Facts about an execution; the key slots; the IC guarantees on the good event. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-! ## Key slots -/

theorem slot_arith (n D i j kind : ℕ) (hD : D < n) (hi : i < n) (hj : j < n) (hiD : i ≠ D)
    (hjD : j ≠ D) (hij : i ≠ j) (hk : kind < 2) (co : ℕ) (hco : co < 3) :
    3 * earlyPos n D kind i j + 2 < mWS n ∧
    (3 * earlyPos n D kind i j + co) / 3 = earlyPos n D kind i j ∧
    (3 * earlyPos n D kind i j + co) % 3 = co ∧
    earlyPos n D kind i j / ((n - 1) * (n - 2)) = kind ∧
    (let a := earlyPos n D kind i j % ((n - 1) * (n - 2)) / (n - 2)
     (if a < D then a else a + 1) = i) ∧
    (let b := earlyPos n D kind i j % ((n - 1) * (n - 2)) % (n - 2)
     (if b < min D i then b else if b + 1 < max D i then b + 1 else b + 2) = j) := by
  have hn : 3 ≤ n := by omega
  set ri := if i < D then i else i - 1 with hri
  set rj := j - (if D < j then 1 else 0) - (if i < j then 1 else 0) with hrj
  have h1 : ri < n - 1 := by rw [hri]; split_ifs <;> omega
  have h2 : rj < n - 2 := by rw [hrj]; split_ifs <;> omega
  have hp : earlyPos n D kind i j = kind * ((n - 1) * (n - 2)) + (ri * (n - 2) + rj) := by
    unfold earlyPos
    simp only [← hri, ← hrj]
    ring
  have h3 : ri * (n - 2) + rj < (n - 1) * (n - 2) := by
    have : (ri + 1) * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this
    omega
  have hpos : 0 < (n - 1) * (n - 2) := by omega
  have hmod : earlyPos n D kind i j % ((n - 1) * (n - 2)) = ri * (n - 2) + rj := by
    rw [hp, Nat.mul_comm kind, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  have ha : (ri * (n - 2) + rj) / (n - 2) = ri := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, Nat.zero_add]
  have hb : (ri * (n - 2) + rj) % (n - 2) = rj := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_⟩
  · have : kind * ((n - 1) * (n - 2)) ≤ 1 * ((n - 1) * (n - 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : mWS n = 6 * ((n - 1) * (n - 2)) := by unfold mWS; rw [mul_assoc]
    rw [e, hp]
    omega
  · rw [hp, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h3, Nat.zero_add]
  · simp only [hmod, ha]
    rw [hri]; split_ifs <;> omega
  · simp only [hmod, hb]
    rw [hrj]; split_ifs <;> omega

section Slots

variable (P : Params) (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼)

theorem vkVec_at (kind : ℕ) (hk : kind < 2) (i j : Fin P.n) (hi : i ≠ P.dealer)
    (hj : j ≠ P.dealer) (hij : i ≠ j) (co : ℕ) (hco : co < 3)
    (h : 3 * earlyPos P.n P.dealer kind i j + co < mWS P.n) :
    vkVec P c v ⟨3 * earlyPos P.n P.dealer kind i j + co, h⟩ =
      let k := storedKey P c v (if kind = 0 then Label.S i j else Label.Q i j)
      if co = 0 then k.1 else if co = 1 then k.2.1 else k.2.2 := by
  obtain ⟨_, a1, a2, a3, a4, a5⟩ := slot_arith P.n P.dealer i j kind P.dealer.2 i.2 j.2
    (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)) (fun e => hij (Fin.ext e)) hk co hco
  simp only [] at a4 a5
  unfold vkVec
  simp only [a1, a2, a3, a4, a5]
  rw [dif_pos ⟨i.2, j.2⟩]

theorem slot_vkVec (L : EarlyLabel P.n) (hL : IsTable (t := P.t) P.dealer L.toLabel) :
    slotOf P.dealer (vkVec P c v) L = storedKey P c v L.toLabel := by
  have main : ∀ (kind : ℕ) (hk : kind < 2) (i j : Fin P.n), i ≠ P.dealer → j ≠ P.dealer →
      i ≠ j →
      (if h : 3 * earlyPos P.n P.dealer kind i j + 2 < mWS P.n then
        (vkVec P c v ⟨3 * earlyPos P.n P.dealer kind i j, by omega⟩,
          vkVec P c v ⟨3 * earlyPos P.n P.dealer kind i j + 1, by omega⟩,
          vkVec P c v ⟨3 * earlyPos P.n P.dealer kind i j + 2, h⟩)
      else (0, 0, 0)) = storedKey P c v (if kind = 0 then Label.S i j else Label.Q i j) := by
    intro kind hk i j hi hj hij
    have h := (slot_arith P.n P.dealer i j kind P.dealer.2 i.2 j.2
      (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)) (fun e => hij (Fin.ext e)) hk 0
      (by omega)).1
    rw [dif_pos h]
    have e0 := vkVec_at P c v kind hk i j hi hj hij 0 (by omega) (by omega)
    have e1 := vkVec_at P c v kind hk i j hi hj hij 1 (by omega) (by omega)
    have e2 := vkVec_at P c v kind hk i j hi hj hij 2 (by omega) h
    exact Prod.ext e0 (Prod.ext e1 e2)
  cases L with
  | S i j =>
    obtain ⟨hi, hj, hij⟩ := hL
    exact main 0 (by omega) i j hi hj hij
  | Q i j =>
    obtain ⟨hi, hj, hij⟩ := hL
    exact main 1 (by omega) i j hi hj hij

end Slots

/-! ## Facts about executions -/

section Facts

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}
variable {R : Run (𝔼 := 𝔼) cfg P}

/-- The public sharing data of a run. -/
noncomputable abbrev Gam (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) :
    WSSTranscript 𝔽 𝔼 P.n P.t P.h :=
  transcript P (E C R P.dealer)

theorem transcript_E (i : Fin P.n) : transcript P (E C R i) = Gam C R := rfl

theorem offIC_lt (L : Label P.n P.t) (s : ℕ) (hs : s < blk P) :
    offIC P L + s < (kindsAt P 0).length := (kinds0_ic L s hs).1

theorem icAlpha_mem (hadm : CfgAdm cfg P) (i w : Fin P.n) (L : Label P.n P.t) :
    icAlpha P (E C R i) L w ∈ (cfg P).ic.A := by
  have hs : 2 * (dlt P + 1) + w.val < blk P := by have := w.2; unfold blk; omega
  obtain ⟨hlt, hK⟩ := kinds0_ic L _ hs
  rw [if_neg (by omega)] at hK
  have e : offIC P L + 2 * (dlt P + 1) + w.val = offIC P L + (2 * (dlt P + 1) + w.val) := by omega
  unfold icAlpha
  rw [E_coins0, e, cf_dec_A 0 _ _ hlt hK ⟨_, hadm.1.α0_mem⟩]
  exact Subtype.coe_prop _

theorem icF_deg (i : Fin P.n) (L : Label P.n P.t) (hh : 1 ≤ P.h) (v : WView 𝔽 𝔼)
    (c : WSSCfg 𝔽 P) : (icF P c v L).natDegree ≤ dlt P := by
  unfold icF
  refine le_trans (natDegree_add_le _ _) (max_le (natDegree_polyOf_le _) ?_)
  refine le_trans (natDegree_interp_le _ _) ?_
  change P.h - 1 ≤ P.h + P.t - 1
  omega

theorem icG_deg (L : Label P.n P.t) (v : WView 𝔽 𝔼) : (icG P v L).natDegree ≤ dlt P :=
  natDegree_polyOf_le _

theorem val_icF (v : WView 𝔽 𝔼) (c : WSSCfg 𝔽 P) (hβ : Function.Injective c.β)
    (L : Label P.n P.t) : val c.ic (icF P c v L) = icMsg P c v L := by
  unfold icF
  rw [val_add, val_interp _ hβ]
  abel

theorem priv0_honest' (hv : P.Valid) {s : Fin P.n} (hs : s ∉ C) (h : Fin P.n) :
    (E C R h).privFrom 0 s = some (r0Priv P (cfg P) (E C R s) s h) := by
  rw [E_priv0, priv0_honest C R hv hs]

theorem r0_keys_only (v : WView 𝔽 𝔼) (c : WSSCfg 𝔽 P) (i j : Fin P.n) (L : Label P.n P.t)
    (it : Item 𝔽 𝔼)
    (h : it ∈ (if IsTable P.dealer L ∧ lsender P.dealer L = i then
      (if lholder P.dealer L = j then
          [Item.pair (labelCode L) (coeffList (dlt P) (icF P c v L))
            (coeffList (dlt P) (icG P v L))]
        else []) ++
        [Item.key (labelCode L) (senderKey (icAlpha P v L j) (icF P c v L) (icG P v L))]
    else [])) :
    it = Item.pair (labelCode L) (coeffList (dlt P) (icF P c v L))
          (coeffList (dlt P) (icG P v L)) ∨
      it = Item.key (labelCode L) (senderKey (icAlpha P v L j) (icF P c v L) (icG P v L)) := by
  split_ifs at h
  · simpa using h
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    exact Or.inr h
  · simp at h

theorem heldPair_honest (hv : P.Valid) (hadm : CfgAdm cfg P) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C) :
    heldPair P (E C R (lholder P.dealer L)) L =
      some (icF P (cfg P) (E C R (lsender P.dealer L)) L,
        icG P (E C R (lsender P.dealer L)) L) := by
  have hh : 1 ≤ P.h := hadm.1.h_pos
  set s := lsender P.dealer L with hsd
  set v := E C R s with hvd
  have hpick : pick (fun it => match it with
        | .pair cd F G => if cd = labelCode L then some (F, G) else none
        | _ => none) (some (r0Priv P (cfg P) v s (lholder P.dealer L))) =
      some (coeffList (dlt P) (icF P (cfg P) v L), coeffList (dlt P) (icG P v L)) := by
    unfold pick r0Priv
    rw [Option.bind_some, findSome?_flatMap_single _ _ _ L (mem_allLabels L) (fun L' _ hne => by
      rw [List.findSome?_eq_none_iff]
      intro it hit
      rcases r0_keys_only v (cfg P) _ _ L' it hit with rfl | rfl
      · exact if_neg fun e => hne (labelCode_inj _ _ e)
      · rfl)]
    rw [if_pos ⟨hL, hsd.symm⟩, if_pos rfl]
    simp
  unfold heldPair
  rw [← hsd, priv0_honest' hv hs, ← hvd]
  erw [hpick]
  simp only
  have d1 := icF_deg s L hh v (cfg P)
  have d2 := icG_deg L v
  rw [polyOfList_coeffList _ _ d1, polyOfList_coeffList _ _ d2, if_pos ⟨d1, d2⟩]

theorem xv_honest (hv : P.Valid) (hadm : CfgAdm cfg P) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C) :
    xv P (cfg P) (E C R (lholder P.dealer L)) L =
      some (icMsg P (cfg P) (E C R (lsender P.dealer L)) L) := by
  unfold xv
  rw [heldPair_honest hv hadm L hL hs]
  exact congrArg some (val_icF _ _ hadm.1.β_inj L)

theorem storedKey_honest (hv : P.Valid) (hadm : CfgAdm cfg P) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C) (w : Fin P.n) :
    storedKey P (cfg P) (E C R w) L =
      senderKey (icAlpha P (E C R (lsender P.dealer L)) L w)
        (icF P (cfg P) (E C R (lsender P.dealer L)) L)
        (icG P (E C R (lsender P.dealer L)) L) := by
  set s := lsender P.dealer L with hsd
  set v := E C R s with hvd
  have hpick : pick (fun it => match it with
        | .key cd k => if cd = labelCode L then some k else none
        | _ => none) (some (r0Priv P (cfg P) v s w)) =
      some (senderKey (icAlpha P v L w) (icF P (cfg P) v L) (icG P v L)) := by
    unfold pick r0Priv
    rw [Option.bind_some, findSome?_flatMap_single _ _ _ L (mem_allLabels L) (fun L' _ hne => by
      rw [List.findSome?_eq_none_iff]
      intro it hit
      rcases r0_keys_only v (cfg P) _ _ L' it hit with rfl | rfl
      · rfl
      · exact if_neg fun e => hne (labelCode_inj _ _ e))]
    rw [if_pos ⟨hL, hsd.symm⟩, List.findSome?_append]
    split_ifs <;> simp
  unfold storedKey
  rw [← hsd, priv0_honest' hv hs, ← hvd]
  erw [hpick]
  unfold norm
  simp only
  rw [if_pos]
  exact ⟨_, icAlpha_mem hadm s w L, rfl⟩

theorem keyValid_stored (hadm : CfgAdm cfg P) (v : WView 𝔽 𝔼) (L : Label P.n P.t) :
    KeyValid (cfg P).ic (storedKey P (cfg P) v L) := by
  have h0 : KeyValid (𝔼 := 𝔼) (cfg P).ic (algebraMap 𝔽 𝔼 (cfg P).ic.α0, 0, 0) :=
    ⟨_, hadm.1.α0_mem, rfl⟩
  unfold storedKey norm
  split
  · split_ifs with h
    · exact h
    · exact h0
  · exact h0

theorem Gam_cp (hv : P.Valid) (L : Label P.n P.t) (hL : IsTable P.dealer L)
    (hi : lholder P.dealer L ∉ C) :
    (Gam C R).cp L = some (match heldPair P (E C R (lholder P.dealer L)) L with
      | some (F, G) =>
        (cf (dec P (cfg P).ic 1 (R.w1 (lholder P.dealer L))) (labelIdx L),
          polyOfList (coeffList (dlt P) (Polynomial.C (algebraMap 𝔽 𝔼
            (cf (dec P (cfg P).ic 1 (R.w1 (lholder P.dealer L))) (labelIdx L))) * F + G)))
      | none => (0, polyOfList [])) := by
  change pick _ ((E C R (lholder P.dealer L)).bcFrom 1 (lholder P.dealer L)) = _
  rw [E_bc1, bc1_honest C R hv hi]
  exact pick_cp P (cfg P) _ L hL _ rfl

theorem Gam_bc1 {β : Type} (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C)
    (f : Item 𝔽 𝔼 → Option β) (h : Fin P.n) :
    pick f ((E C R h).bcFrom 1 i) = (r1Bc P (cfg P) (E C R i) i).findSome? f := by
  rw [E_bc1, bc1_honest C R hv hi]
  rfl

theorem Gam_bc2 {β : Type} (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C)
    (f : Item 𝔽 𝔼 → Option β) (h : Fin P.n) :
    pick f ((E C R h).bcFrom 2 i) = (r2Bc P (cfg P) (E C R i) i).findSome? f := by
  rw [E_bc2, bc2_honest C R hv hi]
  rfl

theorem Gam_inv (hv : P.Valid) {i : Fin P.n} (hi : i ∉ C) (hiD : i ≠ P.dealer) :
    (Gam C R).inv i = invFlag P (cfg P) (E C R i) i := by
  change (pick _ ((E C R P.dealer).bcFrom 1 i)).getD true = _
  rw [Gam_bc1 (cfg := cfg) hv hi]
  erw [pick_inv P (cfg P) _ i hiD]
  rfl

theorem Gam_phi (hv : P.Valid) {i j : Fin P.n} (hi : i ∉ C) (hiD : i ≠ P.dealer)
    (hjD : j ≠ P.dealer) (hij : j ≠ i) :
    (Gam C R).phi i j = phiFlag P (cfg P) (E C R i) i j := by
  change (pick _ ((E C R P.dealer).bcFrom 1 i)).getD true = _
  rw [Gam_bc1 (cfg := cfg) hv hi,
    pick_row P (cfg P) _ i j hiD hjD hij _ (fun _ _ _ => rfl) (fun _ => rfl)
      (fun j' h => ⟨fun _ => if_neg fun e => h (Fin.ext e), fun _ => rfl, fun _ => rfl⟩)]
  unfold rowBlock
  rw [if_pos ⟨hjD, hij⟩]
  simp

theorem Gam_a (hv : P.Valid) {i j : Fin P.n} (hi : i ∉ C) (hiD : i ≠ P.dealer)
    (hjD : j ≠ P.dealer) (hij : j ≠ i) :
    (Gam C R).a i j = some (rowEval (gRow P (cfg P) (E C R i) i) ((cfg P).pt j) +
      pad P (E C R i) j) := by
  change (pick _ ((E C R P.dealer).bcFrom 1 i)).bind (vecOfList P.h) = _
  rw [Gam_bc1 (cfg := cfg) hv hi,
    pick_row P (cfg P) _ i j hiD hjD hij _ (fun _ _ _ => rfl) (fun _ => rfl)
      (fun j' h => ⟨fun _ => rfl, fun _ => if_neg fun e => h (Fin.ext e), fun _ => rfl⟩)]
  unfold rowBlock
  rw [if_pos ⟨hjD, hij⟩]
  simp [vecOfList_ofFn]

theorem Gam_b (hv : P.Valid) {i j : Fin P.n} (hi : i ∉ C) (hiD : i ≠ P.dealer)
    (hjD : j ≠ P.dealer) (hij : j ≠ i) :
    (Gam C R).b i j = (inPad P (cfg P) (E C R i) i j).map
      (rowEval (gRow P (cfg P) (E C R i) i) ((cfg P).pt j) + ·) := by
  change (pick _ ((E C R P.dealer).bcFrom 1 i)).bind (vecOfList P.h) = _
  rw [Gam_bc1 (cfg := cfg) hv hi,
    pick_row P (cfg P) _ i j hiD hjD hij _ (fun _ _ _ => rfl) (fun _ => rfl)
      (fun j' h => ⟨fun _ => rfl, fun _ => rfl, fun _ => if_neg fun e => h (Fin.ext e)⟩)]
  unfold rowBlock
  rw [if_pos ⟨hjD, hij⟩]
  rcases inPad P (cfg P) (E C R i) i j with _ | r
  · simp
  · simp [vecOfList_ofFn]

theorem Gam_aD (hv : P.Valid) (hD : P.dealer ∉ C) {i j : Fin P.n} (hiD : i ≠ P.dealer)
    (hjD : j ≠ P.dealer) (hij : i ≠ j) :
    (Gam C R).aD i j = (xv P (cfg P) (E C R P.dealer) (.Q i j)).map
      (bval P (cfg P) (E C R P.dealer) i j + ·) := by
  change (pick _ ((E C R P.dealer).bcFrom 1 P.dealer)).bind (vecOfList P.h) = _
  rw [Gam_bc1 (cfg := cfg) hv hD,
    pick_deal P (cfg P) _ i j _ (fun _ _ _ => rfl)
      (fun i' j' h => ⟨fun _ => if_neg fun e => h ⟨Fin.ext e.1, Fin.ext e.2⟩, fun _ => rfl⟩)]
  unfold dealBlock
  rw [if_pos ⟨hiD, hjD, hij⟩]
  rcases xv P (cfg P) (E C R P.dealer) (.Q i j) with _ | r
  · rcases xv P (cfg P) (E C R P.dealer) (.Q j i) with _ | s <;> simp
  · simp [vecOfList_ofFn]

theorem Gam_bD (hv : P.Valid) (hD : P.dealer ∉ C) {i j : Fin P.n} (hiD : i ≠ P.dealer)
    (hjD : j ≠ P.dealer) (hij : i ≠ j) :
    (Gam C R).bD i j = (xv P (cfg P) (E C R P.dealer) (.Q j i)).map
      (bval P (cfg P) (E C R P.dealer) i j + ·) := by
  change (pick _ ((E C R P.dealer).bcFrom 1 P.dealer)).bind (vecOfList P.h) = _
  rw [Gam_bc1 (cfg := cfg) hv hD,
    pick_deal P (cfg P) _ i j _ (fun _ _ _ => rfl)
      (fun i' j' h => ⟨fun _ => rfl, fun _ => if_neg fun e => h ⟨Fin.ext e.1, Fin.ext e.2⟩⟩)]
  unfold dealBlock
  rw [if_pos ⟨hiD, hjD, hij⟩]
  rcases xv P (cfg P) (E C R P.dealer) (.Q j i) with _ | r
  · rcases xv P (cfg P) (E C R P.dealer) (.Q i j) with _ | s <;> simp
  · rcases xv P (cfg P) (E C R P.dealer) (.Q i j) with _ | s <;> simp [vecOfList_ofFn]

theorem Gam_rep (hv : P.Valid) (L : Label P.n P.t) (hL : IsTable P.dealer L)
    (hs : lsender P.dealer L ∉ C) :
    (Gam C R).rep L = if chat P (cfg P) (E C R (lsender P.dealer L)) L then
      some (icMsg P (cfg P) (E C R (lsender P.dealer L)) L) else none := by
  change ((pick _ ((E C R P.dealer).bcFrom 2 (lsender P.dealer L))).bind id).bind
    (vecOfList P.h) = _
  rw [Gam_bc2 (cfg := cfg) hv hs]
  erw [pick_fin P (cfg P) _ L hL _ rfl]
  split_ifs
  · simp [vecOfList_ofFn]
  · simp

theorem Gam_U (hv : P.Valid) (hD : P.dealer ∉ C) :
    (Gam C R).U = some (Uplan P (cfg P) (E C R P.dealer)) := by
  change (pick _ ((E C R P.dealer).bcFrom 2 P.dealer)).bind (finsetOf P.n) = _
  rw [Gam_bc2 (cfg := cfg) hv hD]
  erw [pick_U P (cfg P), Option.bind_some, finsetOf_repSet]

theorem Gam_u (hv : P.Valid) (hD : P.dealer ∉ C) (k : Fin P.n)
    (hk : k ∈ Uplan P (cfg P) (E C R P.dealer)) :
    (Gam C R).u k = some (rowOfCoeffs (fun l => gamma P (cfg P) (E C R P.dealer) k l)) := by
  change (pick _ ((E C R P.dealer).bcFrom 2 P.dealer)).bind (rowsOf P.h) = _
  rw [Gam_bc2 (cfg := cfg) hv hD]
  erw [pick_u P (cfg P), if_pos hk, Option.bind_some]
  unfold rowsOf
  rw [if_pos (by simp)]
  congr 1
  funext r
  rw [getD_ofFn _ _ _ r.2, polyOfList_coeffList]
  exact natDegree_rowOfCoeffs_le _ _

theorem Gam_candS (hv : P.Valid) {i j : Fin P.n} (hi : i ∉ C) (hiD : i ≠ P.dealer) :
    (Gam C R).cand (.S i j) = if revS P (cfg P) (E C R i) i j then
      some (candVal P (cfg P) (E C R i) (.S i j)) else none := by
  change pick (readCand P (.S i j)) ((E C R P.dealer).bcFrom 2 i) = _
  rw [Gam_bc2 (cfg := cfg) hv hi, pick_candS P (cfg P) _ i j hiD]

theorem Gam_candQ (hv : P.Valid) (hD : P.dealer ∉ C) (i j : Fin P.n) :
    (Gam C R).cand (.Q i j) =
      if i ≠ P.dealer ∧ j ≠ P.dealer ∧ i ≠ j ∧ i ∉ Uplan P (cfg P) (E C R P.dealer) ∧
        j ∈ Uplan P (cfg P) (E C R P.dealer) then
        some (candVal P (cfg P) (E C R P.dealer) (.Q i j)) else none := by
  change pick (readCand P (.Q i j)) ((E C R P.dealer).bcFrom 2 P.dealer) = _
  rw [Gam_bc2 (cfg := cfg) hv hD, pick_candQ P (cfg P)]

/-! ## The delivered openings -/

/-- The openings delivered in the reconstruction round, as the decoder reads them. -/
noncomputable def tauOf (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) :
    WSSOpening 𝔼 P.n P.t P.h :=
  toOpening P fun j => ((T3 C R).bcast j).bind parseOpening

theorem tau_honest (hv : P.Valid) {w : Fin P.n} (hw : w ∉ C) :
    ((T3 C R).bcast w).bind parseOpening = some (openingOf P (cfg P) (E C R w) w) := by
  rw [bc3_honest C R hv hw, Option.bind_some, parseOpening_recon]

theorem tau_late (hv : P.Valid) (L : Label P.n P.t) (hh : lholder P.dealer L ∉ C) :
    (tauOf C R).late L =
      (openingOf P (cfg P) (E C R (lholder P.dealer L)) (lholder P.dealer L)).findSome?
        (readLate P L) := by
  change pick (readLate P L) (((T3 C R).bcast (lholder P.dealer L)).bind parseOpening) = _
  rw [tau_honest hv hh]
  rfl

theorem tau_fallback (hv : P.Valid) (hD : P.dealer ∉ C) :
    (tauOf C R).fallback = some (sVec P (E C R P.dealer)) := by
  change (pick _ (((T3 C R).bcast P.dealer).bind parseOpening)).bind (vecOfList P.h) = _
  rw [tau_honest hv hD]
  unfold openingOf
  rw [if_neg (not_not_intro rfl)]
  simp [pick, vecOfList_ofFn]

/-! ## The good event -/

/-- A proposed assignment holding the stored keys of every honest party. -/
def HC (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) (k : Assignment 𝔼 P.n) : Prop :=
  ∀ w, w ∉ C → ∃ v, k w = some v ∧ ∀ L : EarlyLabel P.n, IsTable (t := P.t) P.dealer L.toLabel →
    v L = storedKey P (cfg P) (E C R w) L.toLabel

/-- The authentication event of Lemma 7.3 for one label and one verifier. -/
structure GoodAt (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) (L : Label P.n P.t)
    (w : Fin P.n) : Prop where
  nonrep : lholder P.dealer L ∉ C → ∀ F G : 𝔼[X],
    heldPair P (E C R (lholder P.dealer L)) L = some (F, G) →
    Accepts (cfg P).ic (val (cfg P).ic F) F
      (holderCheckpoint (cf (dec P (cfg P).ic 1 (R.w1 (lholder P.dealer L))) (labelIdx L)) F G)
      (some (storedKey P (cfg P) (E C R w) L))
  early : lsender P.dealer L ∉ C → ¬ chat P (cfg P) (E C R (lsender P.dealer L)) L →
    ∀ e : EarlyLabel P.n, e.toLabel = L → ∀ x' Q cp, (Gam C R).cand e = some (some (x', Q)) →
      (Gam C R).cp L = some cp →
      Accepts (cfg P).ic x' Q cp (some (storedKey P (cfg P) (E C R w) L)) →
      x' = icMsg P (cfg P) (E C R (lsender P.dealer L)) L
  late : lsender P.dealer L ∉ C → ¬ chat P (cfg P) (E C R (lsender P.dealer L)) L →
    (∀ e : EarlyLabel P.n, e.toLabel ≠ L) →
    ∀ x' Q cp, (tauOf C R).late L = some (x', Q) → (Gam C R).cp L = some cp →
      Accepts (cfg P).ic x' Q cp (some (storedKey P (cfg P) (E C R w) L)) →
      x' = icMsg P (cfg P) (E C R (lsender P.dealer L)) L

def Good (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) : Prop :=
  ∀ L : Label P.n P.t, IsTable P.dealer L → ∀ w, w ∉ C → GoodAt C R L w

theorem honest_card (hv : P.Valid) (hC : C.card ≤ P.t) :
    P.t + 1 ≤ (Finset.univ.filter fun w => w ∉ C).card := by
  have h1 : (Finset.univ.filter fun w : Fin P.n => w ∉ C) = Cᶜ := by
    ext; simp
  rw [h1, Finset.card_compl, Fintype.card_fin]
  unfold Params.Valid at hv
  omega

theorem cp_of_held (hv : P.Valid) (L : Label P.n P.t) (hL : IsTable P.dealer L)
    (hi : lholder P.dealer L ∉ C) (F G : 𝔼[X])
    (h : heldPair P (E C R (lholder P.dealer L)) L = some (F, G)) :
    (Gam C R).cp L = some (holderCheckpoint
      (cf (dec P (cfg P).ic 1 (R.w1 (lholder P.dealer L))) (labelIdx L)) F G) := by
  rw [Gam_cp hv L hL hi, h]
  have hd := heldPair_deg P _ L F G h
  simp only [holderCheckpoint]
  rw [polyOfList_coeffList]
  exact le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_C_mul_le _ _) hd.1) hd.2)

/-- An honest holder's candidate is accepted by every honest verifier's key. -/
theorem accepts_of_good (hv : P.Valid) (hG : Good C R) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hi : lholder P.dealer L ∉ C) (F G : 𝔼[X])
    (h : heldPair P (E C R (lholder P.dealer L)) L = some (F, G)) (w : Fin P.n) (hw : w ∉ C) :
    ∃ cp, (Gam C R).cp L = some cp ∧
      Accepts (cfg P).ic (val (cfg P).ic F) F cp (some (storedKey P (cfg P) (E C R w) L)) :=
  ⟨_, cp_of_held hv L hL hi F G h, (hG L hL w hw).nonrep hi F G h⟩

theorem early_honest_holder (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t)
    (hG : Good C R) (e : EarlyLabel P.n) (hL : IsTable (t := P.t) P.dealer e.toLabel)
    (hi : lholder P.dealer (e.toLabel : Label P.n P.t) ∉ C) (k : Assignment 𝔼 P.n) (hk : HC C R k)
    (F G : 𝔼[X])
    (hheld : heldPair P (E C R (lholder P.dealer (e.toLabel : Label P.n P.t))) e.toLabel = some (F, G))
    (hrep : (Gam C R).rep e.toLabel = none)
    (hcand : (Gam C R).cand e = some (some (val (cfg P).ic F, F))) :
    early (cfg P).wss (Gam C R) e k = .fin (val (cfg P).ic F) := by
  have hcp := cp_of_held hv e.toLabel hL hi F G hheld
  have hact : activated (cfg P).wss (Gam C R) e :=
    Or.inr (by change (Gam C R).cand e ≠ none; rw [hcand]; simp)
  have hval : CandValid (cfg P).ic (val (cfg P).ic F) F :=
    ⟨(heldPair_deg P _ _ F G hheld).1, rfl⟩
  unfold early
  rw [hrep]
  simp only
  rw [if_neg (not_not_intro hact), hcand, hcp]
  simp only
  rw [if_pos hval, if_pos]
  refine le_trans (honest_card hv hC) (Finset.card_le_card fun w hw => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨v, hkv, hvs⟩ := hk w hw
  obtain ⟨cp, hcp', hacc⟩ := accepts_of_good hv hG e.toLabel hL hi F G hheld w hw
  rw [hcp] at hcp'
  cases hcp'
  change Check _ _ _ _ ((k w).map fun v => v e)
  rw [hkv, Option.map_some, hvs e hL]
  exact ⟨⟨_, rfl, keyValid_stored hadm _ _⟩, hacc⟩

theorem early_honest_sender (hv : P.Valid) (hC : C.card ≤ P.t) (hG : Good C R)
    (e : EarlyLabel P.n) (hL : IsTable (t := P.t) P.dealer e.toLabel)
    (hs : lsender P.dealer (e.toLabel : Label P.n P.t) ∉ C) (k : Assignment 𝔼 P.n) (hk : HC C R k)
    (x : Fin P.h → 𝔼) (h : early (cfg P).wss (Gam C R) e k = .fin x) :
    x = icMsg P (cfg P) (E C R (lsender P.dealer (e.toLabel : Label P.n P.t))) e.toLabel := by
  have hrep := Gam_rep (C := C) (R := R) hv e.toLabel hL hs
  by_cases hchat : chat P (cfg P) (E C R (lsender P.dealer (e.toLabel : Label P.n P.t))) e.toLabel
  · rw [if_pos hchat] at hrep
    unfold early at h
    rw [hrep] at h
    simp only at h
    injection h with h
    exact h.symm
  · rw [if_neg hchat] at hrep
    unfold early at h
    rw [hrep] at h
    simp only at h
    split_ifs at h
    split at h
    · rename_i x' Q cp hcand hcp
      split_ifs at h with hval hcount
      injection h with h
      subst h
      -- some accepting vote is honest
      have : ∃ w, w ∉ C ∧ Check (cfg P).ic x' Q cp ((k w).map fun v => v e) := by
        by_contra hcon
        have hsub : (Finset.univ.filter fun w : Fin P.n =>
            Check (cfg P).ic x' Q cp ((k w).map fun v => v e)) ⊆ C := by
          intro w hw
          by_contra hwC
          exact hcon ⟨w, hwC, (Finset.mem_filter.1 hw).2⟩
        have h1 := Finset.card_le_card hsub
        have h2 : P.t + 1 ≤ (Finset.univ.filter fun w : Fin P.n =>
            Check (cfg P).ic x' Q cp ((k w).map fun v => v e)).card := hcount
        omega
      obtain ⟨w, hw, _, hacc⟩ := this
      obtain ⟨v, hkv, hvs⟩ := hk w hw
      rw [hkv, Option.map_some, hvs e hL] at hacc
      exact (hG _ hL w hw).early hs hchat e rfl x' Q cp hcand hcp hacc
    · cases h

theorem late_honest_sender (hv : P.Valid) (hG : Good C R) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C)
    (hlate : ∀ e : EarlyLabel P.n, e.toLabel ≠ L) (i : Fin P.n) (hi : i ∉ C)
    (x : Fin P.h → 𝔼)
    (h : late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R i)) (tauOf C R) L = .fin x) :
    x = icMsg P (cfg P) (E C R (lsender P.dealer L)) L := by
  have hrep := Gam_rep (C := C) (R := R) hv L hL hs
  unfold late at h
  by_cases hchat : chat P (cfg P) (E C R (lsender P.dealer L)) L
  · rw [if_pos hchat] at hrep
    rw [hrep] at h
    simp only at h
    injection h with h
    exact h.symm
  · rw [if_neg hchat] at hrep
    rw [hrep] at h
    simp only at h
    split at h
    · rename_i x' Q cp hcand hcp
      split_ifs at h with hacc
      injection h with h
      subst h
      exact (hG L hL i hi).late hs hchat hlate x' Q cp hcand hcp hacc
    · cases h

theorem late_honest_holder (hv : P.Valid) (hG : Good C R) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hh : lholder P.dealer L ∉ C) (i : Fin P.n) (hi : i ∉ C)
    (F G : 𝔼[X]) (hheld : heldPair P (E C R (lholder P.dealer L)) L = some (F, G))
    (hrep : (Gam C R).rep L = none)
    (hcand : (tauOf C R).late L = some (val (cfg P).ic F, F)) :
    late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R i)) (tauOf C R) L =
      .fin (val (cfg P).ic F) := by
  obtain ⟨cp, hcp, hacc⟩ := accepts_of_good hv hG L hL hh F G hheld i hi
  unfold late
  rw [hrep]
  simp only
  rw [hcand, hcp]
  simp only
  exact if_pos hacc

end Facts

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Lemmas 7.4 and 7.5: the deterministic statements on the good event. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-- Lagrange interpolation at zero, in the decoder's notation. -/
theorem lagrange_zero {ι : Type} [DecidableEq ι] (J : Finset ι) (pt : ι → 𝔽)
    (hpt : Set.InjOn pt J) (f : 𝔼[X]) (t : ℕ) (hf : f.natDegree ≤ t) (hJ : J.card = t + 1) :
    ∑ i ∈ J, algebraMap 𝔽 𝔼 (∏ j ∈ J.erase i, ((0 : 𝔽) - pt j) / (pt i - pt j))
      * f.eval (algebraMap 𝔽 𝔼 (pt i)) = f.eval 0 := by
  have hv : Set.InjOn (fun i => algebraMap 𝔽 𝔼 (pt i)) J := fun a ha b hb h =>
    hpt ha hb ((algebraMap 𝔽 𝔼).injective h)
  have hdeg : f.degree < J.card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : f.natDegree < J.card)
  conv_rhs => rw [Lagrange.eq_interpolate hv hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, mul_comm]
  congr 1
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [eval_prod, map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, map_div₀, map_sub, map_sub, map_zero,
    div_eq_inv_mul]

section Det

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}
variable {R : Run (𝔼 := 𝔼) cfg P}

theorem d_ne (L : Label P.n P.t) (i : Fin P.n) :
    cf (dec (𝔼 := 𝔼) P (cfg P).ic 1 (R.w1 i)) (labelIdx L) ≠ 0 := by
  obtain ⟨h, hK⟩ := kinds1 (P := P) _ (labelIdx_lt L)
  rw [cf_dec_U 1 _ _ h hK]
  exact Units.ne_zero _

/-- No replacement between an honest sender and an honest holder. -/
theorem chat_false (hv : P.Valid) (hadm : CfgAdm cfg P) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C) (hh : lholder P.dealer L ∉ C) :
    ¬ chat P (cfg P) (E C R (lsender P.dealer L)) L := by
  have hheld := heldPair_honest (C := C) (R := R) hv hadm L hL hs
  have hcp := cp_of_held (C := C) (R := R) hv L hL hh _ _ hheld
  have hdF := icF_deg (lsender P.dealer L) L hadm.1.h_pos (E C R (lsender P.dealer L)) (cfg P)
  have hdG := icG_deg L (E C R (lsender P.dealer L))
  unfold chat
  rw [transcript_E, hcp]
  simp only
  unfold senderFinish holderCheckpoint
  rw [if_pos]
  · exact not_false
  refine ⟨⟨d_ne L _, ?_⟩, rfl⟩
  exact le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_C_mul_le _ _) hdF) hdG)

theorem rowEval_gamma (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i j : Fin P.n) :
    rowEval (rowOfCoeffs fun l => gamma P c v i l) (c.pt j) = bval P c v i j := by
  funext r
  unfold rowEval
  rw [eval_rowOfCoeffs]
  unfold gamma bval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  rfl

theorem rowEval_gamma0 (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i : Fin P.n) :
    rowEval (rowOfCoeffs fun l => gamma P c v i l) (0 : 𝔽) = gamma P c v i 0 := by
  funext r
  unfold rowEval
  rw [map_zero, ← coeff_zero_eq_eval_zero]
  exact coeff_rowOfCoeffs (fun l => gamma P c v i l) r 0

theorem bmat_symm (v : WView 𝔽 𝔼) (k l : Fin (P.t + 1)) : bmat P v k l = bmat P v l k := by
  funext r
  unfold bmat
  rw [Nat.min_comm (k : ℕ), Nat.max_comm (k : ℕ)]
  exact if_congr and_comm rfl rfl

theorem bval_symm (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i j : Fin P.n) :
    bval P c v i j = bval P c v j i := by
  funext r
  unfold bval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [bmat_symm v k l]
  ring

theorem E_xv_row (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (k : Fin P.n)
    (hk : k ∉ C) (hkD : k ≠ P.dealer) (l : Fin (P.t + 1)) :
    xv P (cfg P) (E C R k) (.W k l) = some (gamma P (cfg P) (E C R P.dealer) k l) :=
  xv_honest hv hadm (.W k l) hkD hD

/-- For an honest dealer no honest row is triggered. -/
theorem eta_false (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (k : Fin P.n)
    (hk : k ∉ C) (hkD : k ≠ P.dealer) : ¬ eta (cfg P).wss (Gam C R) k := by
  have hW := E_xv_row (C := C) (R := R) hv hadm hD k hk hkD
  have hall : allW P (cfg P) (E C R k) k := fun l => by rw [hW l]; rfl
  have hg : gRow P (cfg P) (E C R k) k =
      rowOfCoeffs fun l => gamma P (cfg P) (E C R P.dealer) k l := by
    unfold gRow
    rw [if_pos hall]
    congr 1
    funext l
    rw [hW l]; rfl
  have hinv : invFlag P (cfg P) (E C R k) k = false := by
    unfold invFlag
    rw [decide_eq_false_iff_not]
    rintro (h | ⟨j, hjD, hjk, h⟩)
    · exact h hall
    · have hS : xv P (cfg P) (E C R k) (.S k j) = some (bval P (cfg P) (E C R P.dealer) k j) :=
        xv_honest hv hadm (.S k j) ⟨hkD, hjD, Ne.symm hjk⟩ hD
      rcases h with h | ⟨x, hx, hne⟩
      · rw [hS] at h; cases h
      · rw [hS] at hx
        cases hx
        rw [hg, rowEval_gamma] at hne
        exact hne rfl
  rintro (h | ⟨j, hjD, hjk, h⟩)
  · change (Gam C R).inv k = true at h
    rw [Gam_inv hv hk hkD, hinv] at h
    cases h
  · apply h
    have hQ : xv P (cfg P) (E C R P.dealer) (.Q k j) = some (pad P (E C R k) j) :=
      xv_honest (C := C) (R := R) hv hadm (.Q k j) ⟨hkD, hjD, Ne.symm hjk⟩ hk
    refine ⟨bval P (cfg P) (E C R P.dealer) k j + pad P (E C R k) j, ?_, ?_⟩
    · change (Gam C R).a k j = _
      rw [Gam_a hv hk hkD hjD hjk, hg, rowEval_gamma]
    · change (Gam C R).aD k j = _
      rw [Gam_aD hv hD hkD hjD (Ne.symm hjk), hQ]
      rfl

theorem Uplan_sub (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) :
    Uplan P (cfg P) (E C R P.dealer) ⊆ C := by
  intro k hk
  by_contra hkC
  obtain ⟨_, hkD, h⟩ := Finset.mem_filter.1 hk
  rcases h with h | ⟨j, hp, h⟩ | ⟨l, h⟩
  · exact eta_false hv hadm hD k hkC hkD h
  · exact chat_false hv hadm (.S k j) hp hD hkC h
  · exact chat_false hv hadm (.W k l) hkD hD hkC h

/-- Lemmas 7.4: an honest dealer's input is always output. -/
theorem honest_dealer (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t)
    (hG : Good C R) (hD : P.dealer ∉ C) (h : Fin P.n) (hh : h ∉ C) (k : Assignment 𝔼 P.n)
    (hk : HC C R k) :
    Dec (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k = some R.x := by
  have hUsub := Uplan_sub (C := C) (R := R) hv hadm hD
  have hU := Gam_U (C := C) (R := R) hv hD
  set Up := Uplan P (cfg P) (E C R P.dealer) with hUp
  have inU_iff : ∀ i, inU (cfg P).wss (Gam C R) i ↔ i ∈ Up := by
    intro i
    constructor
    · rintro ⟨U, h1, h2⟩
      change (Gam C R).U = some U at h1
      rw [hU] at h1
      cases h1
      exact h2
    · exact fun hi => ⟨Up, hU, hi⟩
  have hUrow : ∀ i ∈ Up, i ≠ P.dealer := fun i hi => (Finset.mem_filter.1 hi).2.1
  have hu : ∀ i ∈ Up, (Gam C R).u i =
      some (rowOfCoeffs fun l => gamma P (cfg P) (E C R P.dealer) i l) :=
    fun i hi => Gam_u hv hD i hi
  have repS : ∀ i j, RowPair (cfg P).wss i j → ∀ xr, (Gam C R).rep (.S i j) = some xr →
      chat P (cfg P) (E C R P.dealer) (.S i j) ∧
        xr = bval P (cfg P) (E C R P.dealer) i j := by
    intro i j hp xr h
    rw [Gam_rep (cfg := cfg) hv (.S i j) hp hD] at h
    split_ifs at h with hc
    cases h
    exact ⟨hc, rfl⟩
  have repW : ∀ i l, i ≠ P.dealer → ∀ xr, (Gam C R).rep (.W i l) = some xr →
      chat P (cfg P) (E C R P.dealer) (.W i l) ∧
        xr = gamma P (cfg P) (E C R P.dealer) i l := by
    intro i l hi xr h
    rw [Gam_rep (cfg := cfg) hv (.W i l) hi hD] at h
    split_ifs at h with hc
    cases h
    exact ⟨hc, rfl⟩
  have sTrue : ∀ i j, RowPair (cfg P).wss i j → ∀ x,
      sVal (cfg P).wss (Gam C R) k i j = .fin x → x = bval P (cfg P) (E C R P.dealer) i j := by
    intro i j hp x hs
    unfold sVal at hs
    split_ifs at hs with hi
    · rw [inU_iff] at hi
      rw [hu i hi] at hs
      simp only at hs
      injection hs with hs
      rw [← hs]
      exact rowEval_gamma _ _ _ _
    · exact early_honest_sender hv hC hG (.S i j) hp hD k hk x hs
  have qfin : ∀ i j, RowPair (cfg P).wss i j → i ∉ Up → j ∈ Up →
      (Gam C R).rep (.Q i j) = none →
      ∃ q, xv P (cfg P) (E C R P.dealer) (.Q i j) = some q ∧
        qVal (cfg P).wss (Gam C R) k i j = .fin q := by
    intro i j hp hi hj hrep
    have heta : ¬ eta (cfg P).wss (Gam C R) i := fun he => hi (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hp.1, Or.inl he⟩)
    have haa : eqF ((Gam C R).a i j) ((Gam C R).aD i j) := by
      by_contra hcon
      exact heta (Or.inr ⟨j, hp.2.1, Ne.symm hp.2.2, hcon⟩)
    obtain ⟨v, _, haD⟩ := haa
    rw [Gam_aD hv hD hp.1 hp.2.1 hp.2.2] at haD
    obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.1 haD
    have hheld : ∃ F G, heldPair P (E C R P.dealer) (.Q i j) = some (F, G) ∧
        val (cfg P).ic F = q := by
      unfold xv at hq
      obtain ⟨⟨F, G⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hq
      exact ⟨F, G, h1, h2⟩
    obtain ⟨F, G, hheld, hval⟩ := hheld
    refine ⟨q, hq, ?_⟩
    have hcand : (Gam C R).cand (.Q i j) = some (some (val (cfg P).ic F, F)) := by
      rw [Gam_candQ (cfg := cfg) hv hD, if_pos ⟨hp.1, hp.2.1, hp.2.2, hi, hj⟩]
      unfold candVal
      rw [hheld]
      rfl
    rw [← hval]
    exact early_honest_holder hv hadm hC hG (.Q i j) hp hD k hk F G hheld hrep hcand
  have g1 : G1 (cfg P).wss (Gam C R) := by
    refine ⟨Up, hU, hUrow, le_trans (Finset.card_le_card hUsub) hC, ?_, ?_⟩
    · intro i hi h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, ?_⟩
      rcases h with h | ⟨j, hp, h⟩ | ⟨l, h⟩
      · exact Or.inl h
      · obtain ⟨xr, hxr⟩ := Option.ne_none_iff_exists'.1 h
        exact Or.inr (Or.inl ⟨j, hp, (repS i j hp xr hxr).1⟩)
      · obtain ⟨xr, hxr⟩ := Option.ne_none_iff_exists'.1 h
        exact Or.inr (Or.inr ⟨l, (repW i l hi xr hxr).1⟩)
    · intro i hi
      refine ⟨_, hu i hi, fun c => natDegree_rowOfCoeffs_le _ _, ?_, ?_⟩
      · intro j hp xr hxr
        rw [(repS i j hp xr hxr).2]
        exact rowEval_gamma _ _ _ _
      · intro l xr hxr
        rw [(repW i l (hUrow i hi) xr hxr).2]
        funext c
        exact coeff_rowOfCoeffs _ _ _
  have g2 : G2 (cfg P).wss (Gam C R) k := by
    intro i j hp x y hx hy
    rw [sTrue i j hp x hx, sTrue j i ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩ y hy]
    exact bval_symm _ _ _ _
  have g3 : G3 (cfg P).wss (Gam C R) k := by
    intro i j hp hact
    rcases hrep : (Gam C R).rep (.Q i j) with _ | xr
    · have : i ∉ Up ∧ j ∈ Up := by
        rcases hact with hreq | hc
        · exact ⟨fun h => hreq.1 ((inU_iff _).2 h), (inU_iff _).1 hreq.2⟩
        · change (Gam C R).cand (.Q i j) ≠ none at hc
          rw [Gam_candQ (cfg := cfg) hv hD] at hc
          split_ifs at hc with h
          · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
          · exact absurd rfl hc
      obtain ⟨q, _, hq⟩ := qfin i j hp this.1 this.2 hrep
      exact ⟨q, hq⟩
    · refine ⟨xr, ?_⟩
      unfold qVal early
      have hrep' : (Gam C R).rep (EarlyLabel.Q i j).toLabel = some xr := hrep
      rw [hrep']
  have g4 : G4 (cfg P).wss (Gam C R) k := by
    intro i j hp hi hj hrep
    rw [inU_iff] at hi hj
    obtain ⟨q, hxq, hq⟩ := qfin i j hp hi hj hrep
    refine ⟨bval P (cfg P) (E C R P.dealer) i j + q,
      rowOfCoeffs (fun l => gamma P (cfg P) (E C R P.dealer) j l), q, ?_, ?_, hu j hj, hq, ?_⟩
    · change (Gam C R).aD i j = _
      rw [Gam_aD hv hD hp.1 hp.2.1 hp.2.2, hxq]
      rfl
    · change (Gam C R).bD j i = _
      rw [Gam_bD hv hD hp.2.1 hp.1 (Ne.symm hp.2.2), hxq, bval_symm]
      rfl
    · change _ = rowEval (rowOfCoeffs _) ((cfg P).pt i) + q
      rw [rowEval_gamma, bval_symm]
  unfold Dec
  rw [if_neg (show ¬ Reject (cfg P).wss (Gam C R) k from not_not_intro ⟨g1, g2, g3, g4⟩)]
  congr 1
  -- every retained row is a true row
  have hrow : ∀ i, Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k i →
      rowAtZero (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) i =
        gamma P (cfg P) (E C R P.dealer) i 0 := by
    intro i hret
    unfold rowAtZero
    split_ifs with hi
    · rw [inU_iff] at hi
      rw [hu i hi]
      exact rowEval_gamma0 _ _ _
    · rcases hret.2 with hin | ⟨γ, hγ, _⟩
      · exact absurd hin hi
      rw [hγ]
      simp only
      unfold rowCoeffs at hγ
      split_ifs at hγ with hall
      injection hγ with hγ
      rw [← hγ]
      exact late_honest_sender hv hG (.W i 0) hret.1 hD (fun e => by cases e <;> intro h <;> cases h)
        h hh _ (Classical.choose_spec (hall 0))
  unfold decodeOutput
  split_ifs with hlen
  · set l := retainedList (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k
      with hl
    set J := (l.take ((cfg P).wss.t + 1)).toFinset with hJ
    have hnd : l.Nodup := (List.nodup_finRange _).filter _
    have hJc : J.card = P.t + 1 := by
      rw [hJ, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
      exact Nat.min_eq_left hlen
    have hJr : ∀ i ∈ J,
        Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k i := by
      intro i hi
      have := List.mem_of_mem_take (List.mem_toFinset.1 hi)
      exact of_decide_eq_true (List.mem_filter.1 this).2
    change (∑ i ∈ J, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss J i) •
      rowAtZero (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) i) = R.x
    funext c
    rw [Finset.sum_apply]
    set f : 𝔼[X] := rowOfCoeffs (fun k' : Fin (P.t + 1) =>
      fun r => bmat P (E C R P.dealer) k' 0 r) c with hf
    have hfe : ∀ i : Fin P.n, f.eval (algebraMap 𝔽 𝔼 ((cfg P).pt i)) =
        gamma P (cfg P) (E C R P.dealer) i 0 c := by
      intro i
      rw [hf, eval_rowOfCoeffs]
      rfl
    have hf0 : f.eval 0 = R.x c := by
      rw [hf, ← coeff_zero_eq_eval_zero]
      refine (coeff_rowOfCoeffs _ _ (0 : Fin (P.t + 1))).trans ?_
      unfold bmat sVec
      rw [if_pos ⟨rfl, rfl⟩]
      have : (E C R P.dealer).input = some (List.ofFn R.x) := by
        rw [E_input]; simp [inp]
      rw [this, Option.getD_some, getD_ofFn _ _ _ c.2]
    rw [← hf0, ← lagrange_zero J (cfg P).pt (fun a ha b hb hab =>
      hadm.2.2 a b (hJr a ha).1 (hJr b hb).1 hab) f P.t (natDegree_rowOfCoeffs_le _ _) hJc]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Pi.smul_apply, smul_eq_mul, hrow i (hJr i hi), hfe]
    rfl
  · rw [tau_fallback hv hD, Option.getD_some]
    funext c
    have : (E C R P.dealer).input = some (List.ofFn R.x) := by
      rw [E_input]; simp [inp]
    unfold sVec
    rw [this, Option.getD_some, getD_ofFn _ _ _ c.2]

end Det

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Lemma 7.5: a corrupt dealer. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

section Det

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}
variable {R : Run (𝔼 := 𝔼) cfg P}

/-- The prefix row of an honest party. -/
noncomputable def prow (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) (j : Fin P.n) :
    Fin P.h → 𝔼[X] :=
  if inU (cfg P).wss (Gam C R) j then ((Gam C R).u j).getD 0
  else gRow P (cfg P) (E C R j) j

theorem corrupt_dealer (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t)
    (hG : Good C R) (hD : P.dealer ∈ C) (H0 : Finset (Fin P.n)) (hH0 : ∀ j ∈ H0, j ∉ C)
    (hH0c : H0.card = P.t + 1) (h : Fin P.n) (hh : h ∉ C) (k : Assignment 𝔼 P.n)
    (hk : HC C R k)
    (hrej : ¬ Reject (cfg P).wss (Gam C R) k) :
    decodeOutput (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k =
      ∑ j ∈ H0, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss H0 j) •
        rowEval (prow C R j) (0 : 𝔽) := by
  have hgood : G1 (cfg P).wss (Gam C R) ∧ G2 (cfg P).wss (Gam C R) k ∧
      G3 (cfg P).wss (Gam C R) k ∧ G4 (cfg P).wss (Gam C R) k := not_not.1 hrej
  obtain ⟨⟨U, hU, hUrow, hUcard, hUmem, hUu⟩, g2, g3, g4⟩ := hgood
  have inU_iff : ∀ i, inU (cfg P).wss (Gam C R) i ↔ i ∈ U := by
    intro i
    constructor
    · rintro ⟨U', h1, h2⟩
      change (Gam C R).U = some U' at h1
      change (Gam C R).U = some U at hU
      rw [hU] at h1
      cases h1
      exact h2
    · exact fun hi => ⟨U, hU, hi⟩
  have hrowD : ∀ j, j ∉ C → j ≠ P.dealer := fun j hj e => hj (e ▸ hD)
  have sU : ∀ i j ui, i ∈ U → (Gam C R).u i = some ui →
      sVal (cfg P).wss (Gam C R) k i j = .fin (rowEval ui ((cfg P).pt j)) := by
    intro i j ui hi hui
    unfold sVal
    rw [if_pos ((inU_iff i).2 hi)]
    have hui' : (Gam C R).u i = some ui := hui
    rw [hui']
  -- facts about an honest row holder outside `U`
  have honestOut : ∀ j, j ∉ C → j ∉ U →
      ¬ eta (cfg P).wss (Gam C R) j ∧
      (∀ l : Fin (P.t + 1), xv P (cfg P) (E C R j) (.W j l) =
        some ((xv P (cfg P) (E C R j) (.W j l)).getD 0)) ∧
      gRow P (cfg P) (E C R j) j =
        rowOfCoeffs (fun l => (xv P (cfg P) (E C R j) (.W j l)).getD 0) ∧
      ∀ m, m ≠ P.dealer → m ≠ j → xv P (cfg P) (E C R j) (.S j m) =
        some (rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m)) := by
    intro j hj hjU
    have hjD := hrowD j hj
    have heta : ¬ eta (cfg P).wss (Gam C R) j := fun he => hjU (hUmem j hjD (Or.inl he))
    have hinv : invFlag P (cfg P) (E C R j) j = false := by
      rw [← Gam_inv (C := C) (R := R) hv hj hjD]
      rcases hb : (Gam C R).inv j with _ | _
      · rfl
      · exact absurd (Or.inl hb) heta
    unfold invFlag at hinv
    rw [decide_eq_false_iff_not, not_or, not_not] at hinv
    obtain ⟨hall, hS⟩ := hinv
    have h1 : ∀ l : Fin (P.t + 1), xv P (cfg P) (E C R j) (.W j l) =
        some ((xv P (cfg P) (E C R j) (.W j l)).getD 0) := by
      intro l
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hall l)
      rw [hx]; rfl
    refine ⟨heta, h1, ?_, ?_⟩
    · unfold gRow
      rw [if_pos hall]
    · intro m hmD hmj
      rcases hx : xv P (cfg P) (E C R j) (.S j m) with _ | x
      · exact absurd ⟨m, hmD, hmj, Or.inl hx⟩ hS
      · by_contra hne
        exact hS ⟨m, hmD, hmj, Or.inr ⟨x, hx, fun e => hne (by rw [e])⟩⟩
  -- the S label of an honest row holder outside `U`
  have honestS : ∀ j, j ∉ C → j ∉ U → ∀ m, RowPair (cfg P).wss j m →
      activated (cfg P).wss (Gam C R) (.S j m) →
      sVal (cfg P).wss (Gam C R) k j m =
        .fin (rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m)) := by
    intro j hj hjU m hp hact
    have hjD := hrowD j hj
    obtain ⟨_, _, _, hS⟩ := honestOut j hj hjU
    have hx := hS m hp.2.1 (Ne.symm hp.2.2)
    unfold xv at hx
    obtain ⟨⟨F, G⟩, hheld, hval⟩ := Option.map_eq_some_iff.1 hx
    have hrep : (Gam C R).rep (.S j m) = none := by
      by_contra hne
      exact hjU (hUmem j hjD (Or.inr (Or.inl ⟨m, hp, hne⟩)))
    have hrev : revS P (cfg P) (E C R j) j m := by
      rcases hact with hreq | hc
      · refine ⟨hp.2.1, Ne.symm hp.2.2, ?_⟩
        rcases hreq with h | h | ⟨k', hk'D, hk'j, h⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          change (Gam C R).rep (.R j m) ≠ none at h
          rw [Gam_rep (cfg := cfg) hv (.R j m) hp hj] at h
          split_ifs at h with hc
          · exact hc
          · exact absurd rfl h
        · refine Or.inr (Or.inr ⟨k', hk'D, hk'j, ?_⟩)
          change (Gam C R).rep (.Q j k') ≠ none at h
          rw [Gam_rep (cfg := cfg) hv (.Q j k') ⟨hjD, hk'D, Ne.symm hk'j⟩ hj] at h
          split_ifs at h with hc
          · exact hc
          · exact absurd rfl h
      · change (Gam C R).cand (.S j m) ≠ none at hc
        rw [Gam_candS (cfg := cfg) hv hj hjD] at hc
        split_ifs at hc with h
        · exact h
        · exact absurd rfl hc
    have hcand : (Gam C R).cand (.S j m) = some (some (val (cfg P).ic F, F)) := by
      rw [Gam_candS (cfg := cfg) hv hj hjD, if_pos hrev]
      unfold candVal
      rw [hheld]
      rfl
    have e := early_honest_holder hv hadm hC hG (.S j m) hp hj k hk F G hheld hrep hcand
    unfold sVal
    rw [if_neg (fun h => hjU ((inU_iff j).1 h)), ← hval]
    exact e
  -- LATE labels with an honest holder
  have honestLate : ∀ (L : Label P.n P.t), IsTable P.dealer L → lholder P.dealer L = lholder
        P.dealer L → ∀ (j : Fin P.n), lholder P.dealer L = j → j ∉ C → ∀ x,
      xv P (cfg P) (E C R j) L = some x → (Gam C R).rep L = none →
      (openingOf P (cfg P) (E C R j) j).findSome? (readLate P L) =
        candVal P (cfg P) (E C R j) L →
      late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) L = .fin x := by
    intro L hL _ j hLj hj x hx hrep hop
    subst hLj
    unfold xv at hx
    obtain ⟨⟨F, G⟩, hheld, hval⟩ := Option.map_eq_some_iff.1 hx
    rw [← hval]
    refine late_honest_holder hv hG L hL hj h hh F G hheld hrep ?_
    rw [tau_late hv L hj, hop]
    unfold candVal
    rw [hheld]
    rfl
  have rowC : ∀ j, j ∉ C → j ∉ U →
      ∃ γ, rowCoeffs (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) j = some γ ∧
        rowOfCoeffs γ = gRow P (cfg P) (E C R j) j := by
    intro j hj hjU
    have hjD := hrowD j hj
    obtain ⟨_, h1, h2, _⟩ := honestOut j hj hjU
    have hl : ∀ l : Fin (P.t + 1),
        late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) (.W j l) =
          .fin ((xv P (cfg P) (E C R j) (.W j l)).getD 0) := by
      intro l
      have hrep : (Gam C R).rep (.W j l) = none := by
        by_contra hne
        exact hjU (hUmem j hjD (Or.inr (Or.inr ⟨l, hne⟩)))
      exact honestLate (.W j l) hjD rfl j rfl hj _ (h1 l) hrep (pick_lateW P (cfg P) _ j hjD l)
    have hall : ∀ l : Fin ((cfg P).wss.t + 1), ∃ x,
        late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) (.W j l) =
          .fin x := fun l => ⟨_, hl l⟩
    refine ⟨fun l => Classical.choose (hall l), ?_, ?_⟩
    · unfold rowCoeffs
      rw [dif_pos hall]
    · rw [h2]
      congr 1
      funext l
      have := (Classical.choose_spec (hall l)).symm.trans (hl l)
      injection this
  -- Lemma A.3: retention
  have retain : ∀ j, j ∉ C →
      Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k j := by
    intro j hj
    have hjD := hrowD j hj
    refine ⟨hjD, ?_⟩
    by_cases hjU : j ∈ U
    · exact Or.inl ((inU_iff j).2 hjU)
    right
    obtain ⟨γ, hγ, hγg⟩ := rowC j hj hjU
    obtain ⟨heta, _, _, _⟩ := honestOut j hj hjU
    have hg : rowOfCoeffs γ = gRow P (cfg P) (E C R j) j := hγg
    refine ⟨γ, hγ, ?_, ?_⟩
    · intro m hp hact
      change _ = LVal.fin (rowEval (rowOfCoeffs γ) ((cfg P).pt m))
      rw [hg]
      exact honestS j hj hjU m hp hact
    intro m hp
    have hmD : m ≠ P.dealer := hp.2.1
    have hmj : m ≠ j := Ne.symm hp.2.2
    have ha : (Gam C R).a j m = some (rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m) +
        pad P (E C R j) m) := Gam_a hv hj hjD hmD hmj
    change (_ → ∃ um, (Gam C R).u m = some um ∧
        rowEval (rowOfCoeffs γ) ((cfg P).pt m) = rowEval um ((cfg P).pt j)) ∧
      (∀ v, _ → ∃ aij, (Gam C R).a j m = some aij ∧
        rowEval (rowOfCoeffs γ) ((cfg P).pt m) + v = aij) ∧
      ((Gam C R).rep (.R m j) = none → (Gam C R).phi j m = false →
        ∃ v bij, late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R)
            (.R m j) = .fin v ∧ bn (cfg P).wss (Gam C R) j m = some bij ∧
          bij - v = rowEval (rowOfCoeffs γ) ((cfg P).pt m))
    rw [hg]
    refine ⟨?_, ?_, ?_⟩
    · intro hmU
      rw [inU_iff] at hmU
      obtain ⟨um, hum, _⟩ := hUu m hmU
      refine ⟨um, hum, ?_⟩
      rcases hrep : (Gam C R).rep (.Q j m) with _ | xr
      · have hreq : req (cfg P).wss (Gam C R) (.Q j m) :=
          ⟨fun h => hjU ((inU_iff j).1 h), (inU_iff m).2 hmU⟩
        obtain ⟨q, hq⟩ := g3 j m hp (Or.inl hreq)
        have hqv : q = pad P (E C R j) m := by
          exact early_honest_sender hv hC hG (.Q j m) hp hj k hk q hq
        obtain ⟨v, um', q', haD, _, hum', hq', hv'⟩ :=
          g4 j m hp (fun h => hjU ((inU_iff j).1 h)) ((inU_iff m).2 hmU) hrep
        change (Gam C R).u m = some um' at hum'
        change (Gam C R).u m = some um at hum
        rw [hum] at hum'
        cases hum'
        rw [hq] at hq'
        injection hq' with hq'
        subst hq'
        have haa : eqF ((Gam C R).a j m) ((Gam C R).aD j m) := by
          by_contra hcon
          exact heta (Or.inr ⟨m, hmD, hmj, hcon⟩)
        obtain ⟨w, w1, w2⟩ := haa
        change (Gam C R).aD j m = some v at haD
        rw [haD] at w2
        cases w2
        rw [ha] at w1
        injection w1 with w1
        have := w1.trans hv'
        rw [hqv] at this
        exact add_right_cancel this
      · have hact : activated (cfg P).wss (Gam C R) (.S j m) := by
          refine Or.inl (Or.inr (Or.inr ⟨m, hmD, hmj, ?_⟩))
          change (Gam C R).rep (.Q j m) ≠ none
          rw [hrep]; simp
        exact (g2 j m hp _ _ (honestS j hj hjU m hp hact) (sU m j um hmU hum))
    · intro v hlate
      have := late_honest_sender hv hG (.R j m) hp hj (fun e => by cases e <;> intro h <;> cases h)
        h hh v hlate
      rw [this]
      exact ⟨_, ha, rfl⟩
    · intro hrep hphi
      have hphi' : phiFlag P (cfg P) (E C R j) j m = false := by
        rw [← Gam_phi (C := C) (R := R) hv hj hjD hmD hmj]
        exact hphi
      have hin : ∃ r, inPad P (cfg P) (E C R j) j m = some r := by
        unfold phiFlag at hphi'
        rcases h : inPad P (cfg P) (E C R j) j m with _ | r
        · rw [h] at hphi'; simp at hphi'
        · exact ⟨r, rfl⟩
      obtain ⟨r, hr⟩ := hin
      have hl := honestLate (.R m j) ⟨hmD, hjD, hmj⟩ rfl j rfl hj r hr hrep
        (pick_lateR P (cfg P) _ j m hjD hmD hmj hrep hphi')
      refine ⟨r, rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m) + r, hl, ?_, by abel⟩
      unfold bn
      rw [if_neg (by rw [hphi]; simp)]
      change (Gam C R).b j m = _
      rw [Gam_b hv hj hjD hmD hmj, hr]
      rfl
  -- the retained row of a retained party
  let frow : Fin P.n → Fin P.h → 𝔼[X] := fun m =>
    if inU (cfg P).wss (Gam C R) m then ((Gam C R).u m).getD 0
    else rowOfCoeffs ((rowCoeffs (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h))
      (tauOf C R) m).getD 0)
  have frow_honest : ∀ j, j ∉ C → frow j = prow C R j := by
    intro j hj
    unfold prow
    by_cases hjU : inU (cfg P).wss (Gam C R) j
    · simp only [frow, if_pos hjU]
    · obtain ⟨γ, hγ, hγg⟩ := rowC j hj (fun h => hjU ((inU_iff j).2 h))
      simp only [frow, if_neg hjU]
      rw [hγ]
      exact hγg
  have frow_U : ∀ m, m ∈ U → ∃ um, (Gam C R).u m = some um ∧ frow m = um := by
    intro m hm
    obtain ⟨um, hum, _⟩ := hUu m hm
    refine ⟨um, hum, ?_⟩
    change (Gam C R).u m = some um at hum
    simp only [frow, if_pos ((inU_iff m).2 hm)]
    rw [hum]
    rfl
  have frow_nU : ∀ m, m ∉ U →
      Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k m →
      (∀ j, RowPair (cfg P).wss m j → activated (cfg P).wss (Gam C R) (.S m j) →
          sVal (cfg P).wss (Gam C R) k m j = .fin (rowEval (frow m) ((cfg P).pt j))) ∧
        ∀ j, RowPair (cfg P).wss m j →
          (inU (cfg P).wss (Gam C R) j → ∃ uj, (Gam C R).u j = some uj ∧
              rowEval (frow m) ((cfg P).pt j) = rowEval uj ((cfg P).pt m)) ∧
          (∀ v, late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R)
              (.R m j) = .fin v →
              ∃ aij, (Gam C R).a m j = some aij ∧ rowEval (frow m) ((cfg P).pt j) + v = aij) ∧
          ((Gam C R).rep (.R j m) = none → (Gam C R).phi m j = false →
              ∃ v bij, late (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R)
                  (.R j m) = .fin v ∧ bn (cfg P).wss (Gam C R) m j = some bij ∧
                bij - v = rowEval (frow m) ((cfg P).pt j)) := by
    intro m hm hret
    have hnin : ¬ inU (cfg P).wss (Gam C R) m := fun h => hm ((inU_iff m).1 h)
    rcases hret.2 with hin | ⟨γ, hγ, h1, h2⟩
    · exact absurd hin hnin
    have e : frow m = rowOfCoeffs γ := by
      simp only [frow, if_neg hnin]
      rw [hγ]
      rfl
    rw [e]
    exact ⟨h1, h2⟩
  -- Lemma A.4: reciprocity
  have recip : ∀ m j,
      Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k m →
      j ∉ C → m ≠ j → rowEval (frow m) ((cfg P).pt j) = rowEval (frow j) ((cfg P).pt m) := by
    intro m j hret hj hmj
    have hjD := hrowD j hj
    have hmD : m ≠ P.dealer := hret.1
    have hp : RowPair (cfg P).wss m j := ⟨hmD, hjD, hmj⟩
    have hp' : RowPair (cfg P).wss j m := ⟨hjD, hmD, Ne.symm hmj⟩
    have hretj := retain j hj
    by_cases hmU : m ∈ U
    · obtain ⟨um, hum, em⟩ := frow_U m hmU
      by_cases hjU : j ∈ U
      · obtain ⟨uj, huj, ej⟩ := frow_U j hjU
        rw [em, ej]
        exact g2 m j hp _ _ (sU m j um hmU hum) (sU j m uj hjU huj)
      · obtain ⟨_, h2⟩ := frow_nU j hjU hretj
        obtain ⟨um', hum', heq⟩ := (h2 m hp').1 ((inU_iff m).2 hmU)
        change (Gam C R).u m = some um at hum
        rw [hum] at hum'
        cases hum'
        rw [em]
        exact heq.symm
    obtain ⟨m1, m2⟩ := frow_nU m hmU hret
    by_cases hjU : j ∈ U
    · obtain ⟨uj, huj, ej⟩ := frow_U j hjU
      obtain ⟨uj', huj', heq⟩ := (m2 j hp).1 ((inU_iff j).2 hjU)
      change (Gam C R).u j = some uj at huj
      rw [huj] at huj'
      cases huj'
      rw [ej]
      exact heq
    obtain ⟨j1, _⟩ := frow_nU j hjU hretj
    have both : activated (cfg P).wss (Gam C R) (.S m j) →
        activated (cfg P).wss (Gam C R) (.S j m) →
        rowEval (frow m) ((cfg P).pt j) = rowEval (frow j) ((cfg P).pt m) :=
      fun a b => g2 m j hp _ _ (m1 j hp a) (j1 m hp' b)
    by_cases hcross : eqF ((Gam C R).a m j) (bn (cfg P).wss (Gam C R) j m) ∧
        eqF ((Gam C R).a j m) (bn (cfg P).wss (Gam C R) m j)
    swap
    · rw [not_and_or] at hcross
      refine both (Or.inl (Or.inl ?_)) (Or.inl (Or.inl ?_))
      · rcases hcross with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hcross with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
    by_cases hreps : (Gam C R).rep (.R m j) ≠ none ∧ (Gam C R).rep (.R j m) ≠ none
    · exact both (Or.inl (Or.inr (Or.inl hreps.1))) (Or.inl (Or.inr (Or.inl hreps.2)))
    obtain ⟨⟨y, hy1, hy2⟩, ⟨z, hz1, hz2⟩⟩ := hcross
    have bn_some : ∀ a b x, bn (cfg P).wss (Gam C R) a b = some x →
        (Gam C R).phi a b = false ∧ (Gam C R).b a b = some x := by
      intro a b x h
      unfold bn at h
      split_ifs at h with hp
      exact ⟨Bool.eq_false_iff.2 hp, h⟩
    obtain ⟨hphi_jm, hb_jm⟩ := bn_some _ _ _ hy2
    obtain ⟨hphi_mj, hb_mj⟩ := bn_some _ _ _ hz2
    change (Gam C R).a m j = some y at hy1
    change (Gam C R).a j m = some z at hz1
    have ej : frow j = gRow P (cfg P) (E C R j) j := by
      rw [frow_honest j hj]
      unfold prow
      rw [if_neg (fun h => hjU ((inU_iff j).1 h))]
    have haj : (Gam C R).a j m = some (rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m) +
        pad P (E C R j) m) := Gam_a hv hj hjD hmD hmj
    rw [ej]
    by_cases hrep : (Gam C R).rep (.R j m) = none
    · obtain ⟨v, bij, hl, hbn, hsub⟩ := (m2 j hp).2.2 hrep hphi_mj
      have hv' := late_honest_sender hv hG (.R j m) hp' hj
        (fun e => by cases e <;> intro h <;> cases h) h hh v hl
      change v = pad P (E C R j) m at hv'
      rw [hz2] at hbn
      cases hbn
      rw [hz1] at haj
      injection haj with haj
      rw [← hsub, haj, hv', add_sub_cancel_right]
    · have hrep2 : (Gam C R).rep (.R m j) = none := by
        by_contra hne
        exact hreps ⟨hne, hrep⟩
      have hphi' : phiFlag P (cfg P) (E C R j) j m = false := by
        rw [← Gam_phi (C := C) (R := R) hv hj hjD hmD hmj]
        exact hphi_jm
      have hin : ∃ r, inPad P (cfg P) (E C R j) j m = some r := by
        unfold phiFlag at hphi'
        rcases h : inPad P (cfg P) (E C R j) j m with _ | r
        · rw [h] at hphi'; simp at hphi'
        · exact ⟨r, rfl⟩
      obtain ⟨r, hr⟩ := hin
      have hl := honestLate (.R m j) ⟨hmD, hjD, hmj⟩ rfl j rfl hj r hr hrep2
        (pick_lateR P (cfg P) _ j m hjD hmD hmj hrep2 hphi')
      obtain ⟨aij, haij, hsum⟩ := (m2 j hp).2.1 r hl
      rw [hy1] at haij
      cases haij
      have hb' : (Gam C R).b j m = some (rowEval (gRow P (cfg P) (E C R j) j) ((cfg P).pt m)
          + r) := by
        rw [Gam_b hv hj hjD hmD hmj, hr]
        rfl
      rw [hb_jm] at hb'
      injection hb' with hb'
      exact add_right_cancel (hsum.trans hb')
  -- degrees
  have frow_deg : ∀ m,
      Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k m →
      ∀ c, (frow m c).natDegree ≤ P.t := by
    intro m _ c
    by_cases hm : m ∈ U
    · obtain ⟨um, hum, hdeg, _⟩ := hUu m hm
      obtain ⟨um', hum', e⟩ := frow_U m hm
      change (Gam C R).u m = some um at hum
      change (Gam C R).u m = some um' at hum'
      rw [hum] at hum'
      cases hum'
      rw [e]
      exact hdeg c
    · simp only [frow, if_neg (fun h => hm ((inU_iff m).1 h))]
      exact natDegree_rowOfCoeffs_le _ _
  -- the output
  have hpt : Set.InjOn (cfg P).pt (H0 : Set (Fin P.n)) := fun a ha b hb e =>
    hadm.2.2 a b (hrowD a (hH0 a ha)) (hrowD b (hH0 b hb)) e
  have hlen : P.t + 1 ≤ (retainedList (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h))
      (tauOf C R) k).length := by
    have hnd : (retainedList (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h))
        (tauOf C R) k).Nodup := (List.nodup_finRange _).filter _
    rw [← hH0c, ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card fun j hj => ?_
    rw [List.mem_toFinset]
    exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (retain j (hH0 j hj))⟩
  unfold decodeOutput
  rw [if_pos (show (cfg P).wss.t + 1 ≤ _ from hlen)]
  set l := retainedList (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k
    with hl
  set J := (l.take ((cfg P).wss.t + 1)).toFinset with hJ
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hJc : J.card = P.t + 1 := by
    rw [hJ, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    exact Nat.min_eq_left hlen
  have hJr : ∀ i ∈ J,
      Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) k i := by
    intro i hi
    have := List.mem_of_mem_take (List.mem_toFinset.1 hi)
    exact of_decide_eq_true (List.mem_filter.1 this).2
  have hptJ : Set.InjOn (cfg P).pt (J : Set (Fin P.n)) := fun a ha b hb e =>
    hadm.2.2 a b (hJr a ha).1 (hJr b hb).1 e
  have hzero : ∀ i ∈ J, rowAtZero (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h))
      (tauOf C R) i = rowEval (frow i) (0 : 𝔽) := by
    intro i hi
    unfold rowAtZero
    by_cases hiU : inU (cfg P).wss (Gam C R) i
    · rw [if_pos hiU]
      obtain ⟨um, hum, e⟩ := frow_U i ((inU_iff i).1 hiU)
      have hum' : (Gam C R).u i = some um := hum
      rw [hum', e]
    · rw [if_neg hiU]
      rcases (hJr i hi).2 with hin | ⟨γ, hγ, _⟩
      · exact absurd hin hiU
      have e : frow i = rowOfCoeffs γ := by
        simp only [frow, if_neg hiU]
        rw [hγ]
        rfl
      rw [hγ, e]
      simp only
      funext c
      unfold rowEval
      rw [map_zero, ← coeff_zero_eq_eval_zero]
      exact (coeff_rowOfCoeffs γ c 0).symm
  change (∑ i ∈ J, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss J i) •
    rowAtZero (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) i) = _
  funext c
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  set v : Fin P.n → 𝔼 := fun i => algebraMap 𝔽 𝔼 ((cfg P).pt i) with hvdef
  have hvH : Set.InjOn v (H0 : Set (Fin P.n)) := fun a ha b hb e =>
    hpt ha hb ((algebraMap 𝔽 𝔼).injective e)
  set Gp : 𝔼[X] := Lagrange.interpolate H0 v (fun j => (frow j c).eval 0) with hGp
  have hGdeg : Gp.natDegree ≤ P.t := by
    have h1 := Lagrange.degree_interpolate_le (fun j => (frow j c).eval 0) hvH
    rw [← hGp, hH0c] at h1
    exact natDegree_le_iff_degree_le.2 h1
  have key : ∀ m ∈ J, (frow m c).eval 0 = Gp.eval (v m) := by
    intro m hm
    set Q : 𝔼[X] := ∑ j ∈ H0, Polynomial.C ((Lagrange.basis H0 v j).eval (v m)) * frow j c with hQ
    have hQdeg : Q.natDegree ≤ P.t :=
      natDegree_sum_le_of_forall_le _ _ fun j hj =>
        le_trans (natDegree_C_mul_le _ _) (frow_deg j (retain j (hH0 j hj)) c)
    have hQm : frow m c = Q := by
      refine poly_eq_of_eval H0 v hvH P.t (by omega) _ _ (frow_deg m (hJr m hm) c) hQdeg ?_
      intro a ha
      have haC := hH0 a ha
      have sym : ∀ x : Fin P.n, x ∉ C ∨ x = m → (frow x c).eval (v a) = (frow a c).eval (v x) := by
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]
        have hxr : Retained (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h))
            (tauOf C R) k x := by
          rcases hx with hx | hx
          · exact retain x hx
          · rw [hx]; exact hJr m hm
        exact congrFun (recip x a hxr haC hxa) c
      have h1 : Q.eval (v a) = (frow a c).eval (v m) := by
        rw [hQ, eval_finsetSum]
        have hdeg : (frow a c).degree < H0.card := by
          refine lt_of_le_of_lt degree_le_natDegree ?_
          have := frow_deg a (retain a haC) c
          exact_mod_cast (by omega : (frow a c).natDegree < H0.card)
        conv_rhs => rw [Lagrange.eq_interpolate hvH hdeg]
        rw [Lagrange.interpolate_apply, eval_finsetSum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [eval_mul, eval_mul, eval_C, eval_C, mul_comm, sym j (Or.inl (hH0 j hj))]
      rw [h1]
      exact sym m (Or.inr rfl)
    rw [hQm, hQ, hGp, Lagrange.interpolate_apply, eval_finsetSum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval_mul, eval_mul, eval_C, eval_C, mul_comm]
  have hL : ∑ i ∈ J, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss J i) *
      rowAtZero (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R h)) (tauOf C R) i c =
      Gp.eval 0 := by
    rw [← lagrange_zero J (cfg P).pt hptJ Gp P.t hGdeg hJc]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hzero i hi]
    unfold rowEval
    rw [map_zero, key i hi]
    rfl
  have hR : ∑ j ∈ H0, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss H0 j) *
      rowEval (prow C R j) (0 : 𝔽) c = Gp.eval 0 := by
    rw [← lagrange_zero H0 (cfg P).pt hpt Gp P.t hGdeg hH0c]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← frow_honest j (hH0 j hj)]
    unfold rowEval
    rw [map_zero, hGp]
    rw [show algebraMap 𝔽 𝔼 ((cfg P).pt j) = v j from rfl,
      Lagrange.eval_interpolate_at_node _ hvH hj]
    rfl
  rw [hL]
  exact hR.symm

end Det

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Lemma 7.3: the authentication event has probability at least `1 - ε`. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

theorem uniform_resample_gen {Ω D : Type} [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D]
    (upd : Ω → D → Ω) (get : Ω → D) (h1 : ∀ w a, get (upd w a) = a)
    (h2 : ∀ w a, upd (upd w a) (get w) = w) :
    (PMF.uniformOfFintype Ω).bind (fun w => (PMF.uniformOfFintype D).map (upd w))
      = PMF.uniformOfFintype Ω := by
  let σ : Ω × D → Ω × D := fun p => (upd p.1 p.2, get p.1)
  have hσ : Function.Involutive σ := by
    intro p
    simp only [σ, h1, h2]
  have e1 : (PMF.uniformOfFintype Ω).bind (fun w => (PMF.uniformOfFintype D).map (upd w))
      = ((PMF.uniformOfFintype (Ω × D)).map σ).map Prod.fst := by
    rw [← uniform_prod]
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  have e2 : (PMF.uniformOfFintype (Ω × D)).map σ = PMF.uniformOfFintype (Ω × D) :=
    uniform_map_equiv (hσ.toPerm σ)
  rw [e1, e2, ← uniform_prod]
  simp only [PMF.map_bind, PMF.map_comp]
  have e3 : ∀ w : Ω, (PMF.uniformOfFintype D).map (Prod.fst ∘ Prod.mk w) = PMF.pure w := by
    intro w
    have : (Prod.fst ∘ Prod.mk w : D → _) = Function.const _ w := rfl
    rw [this, PMF.map_const]
  simp only [e3, PMF.bind_pure]

/-- Update one coordinate of one party's coins. -/
def upd2 {n : ℕ} {B : Type} [DecidableEq B] {D : B → Type} (w : Fin n → (k : B) → D k)
    (i : Fin n) (k : B) (a : D k) : Fin n → (k : B) → D k :=
  Function.update w i (Function.update (w i) k a)

theorem uniform_resample2 {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] {D : B → Type}
    [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)] (i : Fin n) (k : B) :
    (PMF.uniformOfFintype (Fin n → (k : B) → D k)).bind (fun w =>
        (PMF.uniformOfFintype (D k)).map (upd2 w i k))
      = PMF.uniformOfFintype (Fin n → (k : B) → D k) := by
  refine uniform_resample_gen (fun w a => upd2 w i k a) (fun w => w i k) (fun w a => ?_)
    (fun w a => ?_)
  · simp [upd2]
  · simp [upd2]

section Coords

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params}

theorem dec_getD_update (r : Fin 4) (I : ICParams 𝔽) (w : Cw (𝔼 := 𝔼) P I r)
    (k0 : Fin (Mods (𝔼 := 𝔼) P I r).length) (a) (k : ℕ) (hk : k ≠ k0.val) (d : WCoin 𝔽 𝔼) :
    (dec P I r (Function.update w k0 a)).getD k d = (dec P I r w).getD k d := by
  by_cases h : k < (kindsAt P r).length
  · rw [dec_getD r _ k h, dec_getD r _ k h]
    rw [Function.update_of_ne]
    intro e
    exact hk (congrArg Fin.val e)
  · have : ∀ w' : Cw (𝔼 := 𝔼) P I r, (dec P I r w').length ≤ k := by
      intro w'
      simp only [dec, decodeCoins, List.length_zipWith]
      exact le_trans (min_le_left _ _) (not_lt.1 h)
    rw [List.getD_eq_default _ _ (this _), List.getD_eq_default _ _ (this _)]

theorem offIC_inj (L L' : Label P.n P.t) (m m' : ℕ) (hm : m < blk P) (hm' : m' < blk P)
    (h : offIC P L + m = offIC P L' + m') : L = L' ∧ m = m' := by
  have h' : labelIdx L * blk P + m = labelIdx L' * blk P + m' := by
    unfold offIC at h
    change offPad P + P.n * P.h + labelIdx L * blk P + m
      = offPad P + P.n * P.h + labelIdx L' * blk P + m' at h
    omega
  have hb : 0 < blk P := by omega
  have q : ∀ a b : ℕ, b < blk P → (a * blk P + b) / blk P = a := by
    intro a b hb'
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hb', Nat.zero_add]
  have e1 := congrArg (· / blk P) h'
  simp only [q _ _ hm, q _ _ hm'] at e1
  rw [e1] at h'
  exact ⟨labelIdx_inj _ _ e1, by omega⟩

theorem bmat_idx_lt (a b : Fin (P.t + 1)) (r : Fin P.h) :
    ((min a b : ℕ) * (P.t + 1) + (max a b : ℕ)) * P.h + r < offPad P := by
  have h1 : (min a b : ℕ) < P.t + 1 := lt_of_le_of_lt (min_le_left _ _) a.2
  have h2 : (max a b : ℕ) < P.t + 1 := max_lt a.2 b.2
  have h3 : (min a b : ℕ) * (P.t + 1) + (max a b : ℕ) < (P.t + 1) * (P.t + 1) := by
    have : ((min a b : ℕ) + 1) * (P.t + 1) ≤ (P.t + 1) * (P.t + 1) := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this
    omega
  have h4 : ((min a b : ℕ) * (P.t + 1) + (max a b : ℕ) + 1) * P.h ≤ offPad P :=
    Nat.mul_le_mul_right _ h3
  rw [Nat.succ_mul] at h4
  have := r.2
  omega

theorem pad_idx_lt (j : Fin P.n) (r : Fin P.h) : offPad P + (j : ℕ) * P.h + r <
    offPad P + P.n * P.h := by
  have : ((j : ℕ) + 1) * P.h ≤ P.n * P.h := Nat.mul_le_mul_right _ j.2
  rw [Nat.succ_mul] at this
  have := r.2
  omega

theorem offIC_ge (L : Label P.n P.t) : offPad P + P.n * P.h ≤ offIC P L := by
  unfold offIC; omega

end Coords

/-! ## Views that differ only in verification points and keys -/

section Core

variable (P : Params) (c : WSSCfg 𝔽 P)

structure Core (v v' : WView 𝔽 𝔼) : Prop where
  input : v.input = v'.input
  bmat : Supplement.bmat P v = Supplement.bmat P v'
  pad : Supplement.pad P v = Supplement.pad P v'
  icF : Supplement.icF P c v = Supplement.icF P c v'
  icG : Supplement.icG P v = Supplement.icG P v'
  held : heldPair P v = heldPair P v'
  coins1 : v.coinsAt 1 = v'.coinsAt 1

variable {P c} {v v' : WView 𝔽 𝔼}

theorem core_icMsg (h : Core P c v v') : icMsg P c v = icMsg P c v' := by
  funext L
  cases L <;> (funext r; simp only [icMsg, gamma, bval, h.bmat, h.pad])

theorem core_r1 (h : Core P c v v') (i : Fin P.n) : r1Bc P c v i = r1Bc P c v' i := by
  have xe : xv P c v = xv P c v' := by funext L; simp only [xv, h.held]
  have ae : allW P c v = allW P c v' := by funext i; simp only [allW, xe]
  have ge : gRow P c v = gRow P c v' := by funext i; simp only [gRow, ae, xe]
  have ie : invFlag P c v = invFlag P c v' := by funext i; simp only [invFlag, ae, xe, ge]
  have pe : inPad P c v = inPad P c v' := by funext i j; simp only [inPad, xe]
  have fe : phiFlag P c v = phiFlag P c v' := by funext i j; simp only [phiFlag, pe]
  have be : bval P c v = bval P c v' := by funext i j r; simp only [bval, h.bmat]
  simp only [r1Bc, h.held, h.coins1, ie, fe, ge, h.pad, pe, xe, be]

theorem core_chat (h : Core P c v v') (hb : ∀ j, v.bcFrom 1 j = v'.bcFrom 1 j) :
    chat P c v = chat P c v' := by
  funext L
  unfold chat
  rw [(tr1_of_bc P hb).cp, core_icMsg h, h.icF, h.icG]

theorem core_cand (h : Core P c v v') : candItem P c v = candItem P c v' := by
  funext L; simp only [candItem, h.held]

theorem core_r2 (h : Core P c v v') (hb : ∀ j, v.bcFrom 1 j = v'.bcFrom 1 j) (i : Fin P.n) :
    r2Bc P c v i = r2Bc P c v' i := by
  have ht := tr1_of_bc P hb
  have de : disp c.wss (transcript P v) = disp c.wss (transcript P v') :=
    funext fun a => funext fun b => disp_congr ht a b
  have ue : Uplan P c v = Uplan P c v' := by
    unfold Uplan
    refine Finset.filter_congr fun k _ => ?_
    simp only [eta_congr ht, core_chat h hb]
  have ge : gamma P c v = gamma P c v' := by funext i l r; simp only [gamma, h.bmat]
  simp only [r2Bc, core_chat h hb, de, ue, core_icMsg h, ge, core_cand h]

theorem core_open (h : Core P c v v') (hb : transcript P v = transcript P v') (w : Fin P.n) :
    openingOf P c v w = openingOf P c v' w := by
  have pe : phiFlag P c v = phiFlag P c v' := by
    funext i j; simp only [phiFlag, inPad, xv, h.held]
  have se : sVec P v = sVec P v' := by funext r; simp only [sVec, h.input]
  simp only [openingOf, hb, core_cand h, pe, se]

end Core

/-! ## Resampling a verification point -/

section Alpha

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}

/-- The coordinate of the point of verifier `w` in label `L`. -/
noncomputable def kA (cfg : (P : Params) → WSSCfg 𝔽 P) (L : Label P.n P.t) (w : Fin P.n) :
    Fin (Mods (𝔼 := 𝔼) P (cfg P).ic 0).length :=
  coord 0 (offIC P L + (2 * (dlt P + 1) + w.val)) (offIC_lt L _ (by
    have := w.2; unfold blk; omega))

theorem kA_kind (L : Label P.n P.t) (w : Fin P.n) :
    ∃ h : offIC P L + (2 * (dlt P + 1) + w.val) < (kindsAt P 0).length,
      (kindsAt P 0)[offIC P L + (2 * (dlt P + 1) + w.val)] = CoinKind.A := by
  obtain ⟨h, hK⟩ := kinds0_ic L (2 * (dlt P + 1) + w.val) (by have := w.2; unfold blk; omega)
  rw [if_neg (by omega)] at hK
  exact ⟨h, hK⟩

variable (R : Run (𝔼 := 𝔼) cfg P) (L : Label P.n P.t) (w s : Fin P.n)
  (a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get (kA (𝔼 := 𝔼) cfg L w) - 1 + 1))

/-- The run with the point of verifier `w` in label `L` (sender `s`) replaced. -/
noncomputable def updA : Run (𝔼 := 𝔼) cfg P :=
  { R with w0 := upd2 R.w0 s (kA cfg L w) a }

theorem updA_coins_ne (i : Fin P.n) (k : ℕ) (d : WCoin 𝔽 𝔼)
    (h : i = s → k ≠ offIC P L + (2 * (dlt P + 1) + w.val)) :
    (dec P (cfg P).ic 0 ((updA R L w s a).w0 i)).getD k d =
      (dec P (cfg P).ic 0 (R.w0 i)).getD k d := by
  unfold updA upd2
  simp only
  by_cases hi : i = s
  · subst hi
    rw [Function.update_self]
    exact dec_getD_update 0 _ _ _ _ k (h rfl) d
  · rw [Function.update_of_ne hi]

theorem updA_ce (v v' : WView 𝔽 𝔼) (i : Fin P.n)
    (hv : v.coinsAt 0 = dec P (cfg P).ic 0 ((updA R L w s a).w0 i))
    (hv' : v'.coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i))
    (k : ℕ) (h : k ≠ offIC P L + (2 * (dlt P + 1) + w.val)) :
    ce (v.coinsAt 0) k = ce (v'.coinsAt 0) k := by
  unfold ce
  rw [hv, hv', updA_coins_ne R L w s a i k _ (fun _ => h)]

theorem kA_ne_low (k : ℕ) (hk : k < offPad P + P.n * P.h) :
    k ≠ offIC P L + (2 * (dlt P + 1) + w.val) := by
  have := offIC_ge (P := P) L
  omega

theorem kA_ne_block (L' : Label P.n P.t) (m : ℕ) (hm : m < 2 * (dlt P + 1)) :
    offIC P L' + m ≠ offIC P L + (2 * (dlt P + 1) + w.val) := by
  intro e
  have := w.2
  have := (offIC_inj L' L m _ (by unfold blk; omega) (by unfold blk; omega) e).2
  omega

/-- The sender-side data of two views is unchanged. -/
theorem updA_data (v v' : WView 𝔽 𝔼) (i : Fin P.n) (hin : v.input = v'.input)
    (hv : v.coinsAt 0 = dec P (cfg P).ic 0 ((updA R L w s a).w0 i))
    (hv' : v'.coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i)) :
    bmat P v = bmat P v' ∧ pad P v = pad P v' ∧ icF P (cfg P) v = icF P (cfg P) v' ∧
      icG P v = icG P v' := by
  have ce_eq := updA_ce R L w s a v v' i hv hv'
  have b : bmat P v = bmat P v' := by
    funext k l r
    unfold bmat sVec
    rw [hin, ce_eq _ (kA_ne_low L w _ (lt_of_lt_of_le (bmat_idx_lt k l r) (Nat.le_add_right _ _)))]
  have p : pad P v = pad P v' := by
    funext j r
    exact ce_eq _ (kA_ne_low L w _ (pad_idx_lt j r))
  have m : icMsg P (cfg P) v = icMsg P (cfg P) v' := by
    funext L'
    cases L' <;> (funext r; simp only [icMsg, gamma, bval, b, p])
  refine ⟨b, p, ?_, ?_⟩
  · funext L'
    have e : (fun k : Fin (dlt P + 1) => ce (v.coinsAt 0) (offIC P L' + k)) =
        fun k : Fin (dlt P + 1) => ce (v'.coinsAt 0) (offIC P L' + k) := by
      funext k
      exact ce_eq _ (kA_ne_block L w L' _ (by have := k.2; omega))
    unfold icF
    simp only [e, m]
  · funext L'
    unfold icG
    congr 1
    funext k
    rw [Nat.add_assoc]
    exact ce_eq _ (kA_ne_block L w L' _ (by have := k.2; omega))

theorem updA_alpha (v v' : WView 𝔽 𝔼) (i : Fin P.n)
    (hv : v.coinsAt 0 = dec P (cfg P).ic 0 ((updA R L w s a).w0 i))
    (hv' : v'.coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i))
    (L' : Label P.n P.t) (j : Fin P.n) (h : L' ≠ L ∨ j ≠ w) :
    icAlpha P v L' j = icAlpha P v' L' j := by
  unfold icAlpha cf
  rw [hv, hv', updA_coins_ne R L w s a i _ _ (fun _ e => ?_)]
  have e' : offIC P L' + (2 * (dlt P + 1) + j.val) = offIC P L + (2 * (dlt P + 1) + w.val) := by
    omega
  have := j.2
  have := w.2
  obtain ⟨h1, h2⟩ := offIC_inj L' L _ _ (by unfold blk; omega) (by unfold blk; omega) e'
  rcases h with h | h
  · exact h h1
  · exact h (Fin.ext (by omega))

theorem findSome?_flatMap_eq {α β γ : Type} (l : List α) (g : α → List β) (f : β → Option γ) :
    (l.flatMap g).findSome? f = l.findSome? (fun x => (g x).findSome? f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (g x).findSome? f <;> rfl

theorem r0_pick {β : Type} (v v' : WView 𝔽 𝔼) (c : WSSCfg 𝔽 P) (i j : Fin P.n)
    (f : Item 𝔽 𝔼 → Option β) (hF : icF P c v = icF P c v') (hG : icG P v = icG P v')
    (hk : ∀ L' : Label P.n P.t,
      f (.key (labelCode L') (senderKey (icAlpha P v L' j) (icF P c v' L') (icG P v' L'))) =
      f (.key (labelCode L') (senderKey (icAlpha P v' L' j) (icF P c v' L') (icG P v' L')))) :
    (r0Priv P c v i j).findSome? f = (r0Priv P c v' i j).findSome? f := by
  unfold r0Priv
  rw [findSome?_flatMap_eq, findSome?_flatMap_eq]
  congr 1
  funext L'
  split_ifs <;> simp only [List.findSome?_append, List.findSome?_cons, List.findSome?_nil, hF,
    hG, hk]

end Alpha

theorem heldPair_pick_congr {P : Params} (v v' : WView 𝔽 𝔼) (L' : Label P.n P.t)
    (h : ∀ f : Item 𝔽 𝔼 → Option (List 𝔼 × List 𝔼), (∀ cd k, f (.key cd k) = none) →
      pick f (v.privFrom 0 (lsender P.dealer L')) =
        pick f (v'.privFrom 0 (lsender P.dealer L'))) :
    heldPair P v L' = heldPair P v' L' := by
  unfold heldPair
  rw [h _ (fun _ _ => rfl)]

theorem storedKey_pick_congr {P : Params} (c : WSSCfg 𝔽 P) (v v' : WView 𝔽 𝔼)
    (L' : Label P.n P.t)
    (h : ∀ f : Item 𝔽 𝔼 → Option (ICKey 𝔼), (∀ cd k, cd ≠ labelCode L' → f (.key cd k) = none) →
      pick f (v.privFrom 0 (lsender P.dealer L')) =
        pick f (v'.privFrom 0 (lsender P.dealer L'))) :
    storedKey P c v L' = storedKey P c v' L' := by
  unfold storedKey
  rw [h _ (fun _ _ hc => if_neg hc)]

section AlphaRun

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}
variable (R : Run (𝔼 := 𝔼) cfg P) (L : Label P.n P.t) (w s : Fin P.n)
  (a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get (kA (𝔼 := 𝔼) cfg L w) - 1 + 1))

theorem SV0_data (i : Fin P.n) :
    bmat P (SV0 (updA R L w s a) i) = bmat P (SV0 R i) ∧
      pad P (SV0 (updA R L w s a) i) = pad P (SV0 R i) ∧
      icF P (cfg P) (SV0 (updA R L w s a) i) = icF P (cfg P) (SV0 R i) ∧
      icG P (SV0 (updA R L w s a) i) = icG P (SV0 R i) :=
  updA_data R L w s a _ _ i rfl rfl rfl

theorem sendFrom0 (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i : Fin P.n) :
    sendFrom P c v i 0 = (fun j => r0Priv P c v i j, []) := by
  unfold sendFrom
  rw [if_pos (show (0 : Fin 4).val = 0 from rfl)]

theorem sendFrom1 (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i : Fin P.n) :
    sendFrom P c v i 1 = (fun _ => [], r1Bc P c v i) := by
  unfold sendFrom
  rw [if_neg (show ¬ (1 : Fin 4).val = 0 by decide), if_pos (show (1 : Fin 4).val = 1 from rfl)]

theorem sendFrom2 (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i : Fin P.n) :
    sendFrom P c v i 2 = (fun _ => [], r2Bc P c v i) := by
  unfold sendFrom
  rw [if_neg (show ¬ (2 : Fin 4).val = 0 by decide), if_neg (show ¬ (2 : Fin 4).val = 1 by decide),
    if_pos (show (2 : Fin 4).val = 2 from rfl)]

theorem sendFrom3 (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼) (i : Fin P.n) :
    sendFrom P c v i 3 =
      (fun _ => [], Item.vk (List.ofFn (vkVec P c v)) :: openingOf P c v i) := by
  unfold sendFrom
  rw [if_neg (show ¬ (3 : Fin 4).val = 0 by decide), if_neg (show ¬ (3 : Fin 4).val = 1 by decide),
    if_neg (show ¬ (3 : Fin 4).val = 2 by decide)]

section ObsEq

variable (R : Run (𝔼 := 𝔼) cfg P)

theorem obs0_eq : obsOf cfg P C 0 (S0 R) (raw P R.w0) =
    (fun i j => if i ∉ C ∧ j ∈ C then some (r0Priv P (cfg P) (SV0 R i) i j) else none,
      fun i => if i ∉ C then some [] else none) := by
  have h : ∀ i, (Pr (𝔼 := 𝔼) cfg).send P i 0 (S0 R i) (raw P R.w0 i) =
      (fun j => r0Priv P (cfg P) (SV0 R i) i j, []) := fun i => sendFrom0 _ _ _
  unfold obsOf
  simp only [h]

theorem obs1_eq : obsOf cfg P C 1 (S1 C R) (raw P R.w1) =
    (fun i j => if i ∉ C ∧ j ∈ C then some [] else none,
      fun i => if i ∉ C then some (r1Bc P (cfg P) (SV1 C R i) i) else none) := by
  have h : ∀ i, (Pr (𝔼 := 𝔼) cfg).send P i 1 (S1 C R i) (raw P R.w1 i) =
      (fun _ => [], r1Bc P (cfg P) (SV1 C R i) i) := fun i => sendFrom1 _ _ _
  unfold obsOf
  simp only [h]

theorem obs2_eq : obsOf cfg P C 2 (S2 C R) (noc P) =
    (fun i j => if i ∉ C ∧ j ∈ C then some [] else none,
      fun i => if i ∉ C then some (r2Bc P (cfg P) (SV2 C R i) i) else none) := by
  have h : ∀ i, (Pr (𝔼 := 𝔼) cfg).send P i 2 (S2 C R i) (noc P i) =
      (fun _ => [], r2Bc P (cfg P) (SV2 C R i) i) := fun i => sendFrom2 _ _ _
  unfold obsOf
  simp only [h]

theorem obs3_eq : obsOf cfg P C 3 (S3 C R) (noc P) =
    (fun i j => if i ∉ C ∧ j ∈ C then some [] else none,
      fun i => if i ∉ C then some (Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C R i))) ::
        openingOf P (cfg P) (SV3 C R i) i) else none) := by
  have h : ∀ i, (Pr (𝔼 := 𝔼) cfg).send P i 3 (S3 C R i) (noc P i) =
      (fun _ => [], Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C R i))) ::
        openingOf P (cfg P) (SV3 C R i) i) := fun i => sendFrom3 _ _ _
  unfold obsOf
  simp only [h]

end ObsEq

/-- Messages to corrupt parties in round 0 do not change. -/
theorem updA_obs0 (hw : w ∉ C) :
    obsOf cfg P C 0 (S0 (updA R L w s a)) (raw P (updA R L w s a).w0) =
      obsOf cfg P C 0 (S0 R) (raw P R.w0) := by
  rw [obs0_eq, obs0_eq]
  refine Prod.ext ?_ rfl
  funext i j
  simp only
  split_ifs with h
  · obtain ⟨_, _, hF, hG⟩ := SV0_data R L w s a i
    have hjw : j ≠ w := fun e => hw (e ▸ h.2)
    have hα : ∀ L', icAlpha P (SV0 (updA R L w s a) i) L' j = icAlpha P (SV0 R i) L' j :=
      fun L' => updA_alpha R L w s a _ _ i rfl rfl L' j (Or.inr hjw)
    refine congrArg some ?_
    unfold r0Priv
    simp only [hF, hG, hα]
  · rfl

theorem updA_priv_pick {β : Type} (hv : P.Valid) (i j : Fin P.n) (f : Item 𝔽 𝔼 → Option β)
    (hk : j ∉ C → ∀ L' : Label P.n P.t,
      f (.key (labelCode L') (senderKey (icAlpha P (SV0 (updA R L w s a) j) L' i)
        (icF P (cfg P) (SV0 R j) L') (icG P (SV0 R j) L'))) =
      f (.key (labelCode L') (senderKey (icAlpha P (SV0 R j) L' i)
        (icF P (cfg P) (SV0 R j) L') (icG P (SV0 R j) L')))) :
    pick f ((E C (updA R L w s a) i).privFrom 0 j) = pick f ((E C R i).privFrom 0 j) := by
  rw [E_priv0, E_priv0]
  by_cases hj : j ∈ C
  · rw [T0_priv, T0_priv, if_pos hj, if_pos hj]
    exact congrArg (fun ch : AdvChoice P (WMsg 𝔽 𝔼) => pick f (capped (Pr cfg) P (ch.1 j i)))
      (show (updA R L w s a).ch0 = R.ch0 from rfl)
  · rw [priv0_honest C _ hv hj, priv0_honest C _ hv hj]
    rw [r0Priv_congr (v := E C (updA R L w s a) j) (v' := SV0 (updA R L w s a) j) (cfg P) rfl rfl,
      r0Priv_congr (v := E C R j) (v' := SV0 R j) (cfg P) rfl rfl]
    obtain ⟨_, _, hF, hG⟩ := SV0_data R L w s a j
    exact r0_pick _ _ (cfg P) j i f hF hG (hk hj)

theorem updA_held (hv : P.Valid) (i : Fin P.n) :
    heldPair P (E C (updA R L w s a) i) = heldPair P (E C R i) := by
  funext L'
  exact heldPair_pick_congr _ _ L' fun f hf =>
    updA_priv_pick (C := C) R L w s a hv i (lsender P.dealer L') f
      (fun _ L'' => (hf _ _).trans (hf _ _).symm)

theorem updA_key (hv : P.Valid) (i : Fin P.n) (L' : Label P.n P.t) (h : L' ≠ L) :
    storedKey P (cfg P) (E C (updA R L w s a) i) L' = storedKey P (cfg P) (E C R i) L' := by
  refine storedKey_pick_congr (cfg P) _ _ L' fun f hf =>
    updA_priv_pick (C := C) R L w s a hv i (lsender P.dealer L') f (fun _ L'' => ?_)
  by_cases e : L'' = L'
  · subst e
    rw [updA_alpha R L w s a (SV0 (updA R L w s a) (lsender P.dealer L''))
      (SV0 R (lsender P.dealer L'')) (lsender P.dealer L'') rfl rfl L'' i (Or.inl h)]
  · have : labelCode L'' ≠ labelCode L' := fun h => e (labelCode_inj _ _ h)
    rw [hf _ _ this, hf _ _ this]

end AlphaRun

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! The probability of the authentication event. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

section Prob

variable (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (C : Finset (Fin P.n))
variable (x : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) (B : RecAdv A)

/-- The law of the coins and adversary choices of a whole execution. -/
noncomputable def Dist : PMF (Run (𝔼 := 𝔼) cfg P × A.σ) :=
  (A.init (if P.dealer ∈ C then some x else none)).bind fun s0 =>
    (U0 cfg P).bind fun w0 => (U1 cfg P).bind fun w1 => fullTail cfg P C x A B s0 w0 w1

theorem exec_Dist : exec (Pr cfg) P C x A B =
    (Dist cfg P C x A B).map fun q => outcomeOf C q.1 q.2 := by
  rw [exec_eq]
  unfold Dist
  simp only [PMF.map_bind]

theorem fullTail_support (s0 : A.σ) (w0 w1) (q : Run (𝔼 := 𝔼) cfg P × A.σ)
    (hq : q ∈ (fullTail cfg P C x A B s0 w0 w1).support) :
    q.1.x = x ∧ q.1.w0 = w0 ∧ q.1.w1 = w1 := by
  unfold fullTail shareTail recTail at hq
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
  obtain ⟨r, ⟨p0, _, p1, _, p2, _, rfl⟩, ch3, _, rfl⟩ := hq
  exact ⟨rfl, rfl, rfl⟩

theorem Dist_support (q : Run (𝔼 := 𝔼) cfg P × A.σ) (hq : q ∈ (Dist cfg P C x A B).support) :
    q.1.x = x := by
  unfold Dist at hq
  simp only [PMF.mem_support_bind_iff] at hq
  obtain ⟨s0, _, w0, _, w1, _, h⟩ := hq
  exact (fullTail_support cfg P C x A B s0 w0 w1 q h).1

variable {cfg P C}

def badN (C : Finset (Fin P.n)) (L : Label P.n P.t) (w : Fin P.n) (R : Run (𝔼 := 𝔼) cfg P) :
    Prop :=
  lholder P.dealer L ∉ C ∧ ∃ F G : 𝔼[X],
    heldPair P (E C R (lholder P.dealer L)) L = some (F, G) ∧
    ¬ Accepts (cfg P).ic (val (cfg P).ic F) F
      (holderCheckpoint (cf (dec P (cfg P).ic 1 (R.w1 (lholder P.dealer L))) (labelIdx L)) F G)
      (some (storedKey P (cfg P) (E C R w) L))

def badU (C : Finset (Fin P.n)) (L : Label P.n P.t) (w : Fin P.n) (R : Run (𝔼 := 𝔼) cfg P) :
    Prop :=
  lsender P.dealer L ∉ C ∧ ¬ chat P (cfg P) (E C R (lsender P.dealer L)) L ∧
    ∃ x' Q cp, ((∃ e : EarlyLabel P.n, e.toLabel = L ∧ (Gam C R).cand e = some (some (x', Q))) ∨
        ((∀ e : EarlyLabel P.n, e.toLabel ≠ L) ∧ (tauOf C R).late L = some (x', Q))) ∧
      (Gam C R).cp L = some cp ∧
      Accepts (cfg P).ic x' Q cp (some (storedKey P (cfg P) (E C R w) L)) ∧
      x' ≠ icMsg P (cfg P) (E C R (lsender P.dealer L)) L

theorem good_of_not_bad (R : Run (𝔼 := 𝔼) cfg P)
    (h : ∀ L : Label P.n P.t, IsTable P.dealer L → ∀ w, w ∉ C →
      ¬ badN C L w R ∧ ¬ badU C L w R) : Good C R := by
  intro L hL w hw
  obtain ⟨hN, hU⟩ := h L hL w hw
  refine ⟨?_, ?_, ?_⟩
  · intro hh F G hheld
    by_contra hcon
    exact hN ⟨hh, F, G, hheld, hcon⟩
  · intro hs hchat e he x' Q cp hcand hcp hacc
    by_contra hne
    exact hU ⟨hs, hchat, x', Q, cp, Or.inl ⟨e, he, hcand⟩, hcp, hacc, hne⟩
  · intro hs hchat hlate x' Q cp hcand hcp hacc
    by_contra hne
    exact hU ⟨hs, hchat, x', Q, cp, Or.inr ⟨hlate, hcand⟩, hcp, hacc, hne⟩

theorem obs0_congr (R R' : Run (𝔼 := 𝔼) cfg P) (hx : R.x = R'.x) (h0 : R.w0 = R'.w0) :
    obsOf cfg P C 0 (S0 R) (raw P R.w0) = obsOf cfg P C 0 (S0 R') (raw P R'.w0) := by
  have h : S0 R = S0 R' := by
    unfold S0 inp
    rw [hx]
  rw [h, h0]

/-! ### Nonrepudiation -/

theorem badN_congr (L : Label P.n P.t) (w : Fin P.n) (R R' : Run (𝔼 := 𝔼) cfg P)
    (hx : R.x = R'.x) (h0 : R.w0 = R'.w0) (hc : R.ch0 = R'.ch0) (h1 : R.w1 = R'.w1)
    (h : badN C L w R) : badN C L w R' := by
  have hT : T0 C R = T0 C R' := by
    unfold T0 S0 inp
    rw [hx, h0, hc]
  have hp : ∀ i j : Fin P.n, (E C R i).privFrom 0 j = (E C R' i).privFrom 0 j := by
    intro i j
    rw [E_priv0, E_priv0, hT]
  have hheld : ∀ i, heldPair P (E C R i) = heldPair P (E C R' i) := by
    intro i; funext L'; unfold heldPair; rw [hp]
  have hkey : ∀ i, storedKey P (cfg P) (E C R i) = storedKey P (cfg P) (E C R' i) := by
    intro i; funext L'; unfold storedKey; rw [hp]
  unfold badN at h ⊢
  rw [← hheld, ← hkey, ← h1]
  exact h

theorem S0_w1 (R : Run (𝔼 := 𝔼) cfg P) (z : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    S0 { R with w1 := z } = S0 R := by
  funext i
  unfold S0 inp
  rfl

theorem T0_w1 (R : Run (𝔼 := 𝔼) cfg P) (z : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    T0 C { R with w1 := z } = T0 C R := by
  unfold T0
  rw [S0_w1]

theorem E_base_w1 (R : Run (𝔼 := 𝔼) cfg P) (z : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1)
    (i : Fin P.n) : Base (E C { R with w1 := z } i) (E C R i) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [E_input, E_input]
    unfold inp
    rfl
  · rw [E_coins0, E_coins0]
  · rw [E_eq, E_eq, T0_w1]
    rfl

theorem nonrep_key (hv : P.Valid) (L : Label P.n P.t) (w : Fin P.n)
    (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (ch0 : AdvChoice P (WMsg 𝔽 𝔼)) :
    (U1 cfg P).toOuterMeasure
        {w1 | badN C L w (mkR cfg P x w0 ch0 w1 (ach P) (ach P) (ach P))} ≤
      ((Fintype.card 𝔽ˣ : ℝ≥0∞))⁻¹ := by
  obtain ⟨hk, hK⟩ := kinds1 (P := P) _ (labelIdx_lt L)
  generalize hi : lholder P.dealer L = i
  have hres := uniform_resample2 (n := P.n)
    (D := fun k : Fin (Mods (𝔼 := 𝔼) P (cfg P).ic 1).length =>
      Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 1).get k - 1 + 1)) i (coord 1 (labelIdx L) hk)
  unfold U1
  rw [← hres]
  refine toOuterMeasure_bind_le _ _ _ _ fun w1 _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  generalize hR : mkR cfg P x w0 ch0 w1 (ach P) (ach P) (ach P) = R
  generalize hkw : storedKey P (cfg P) (E C R w) L = key_w
  have htr : ∀ z, mkR cfg P x w0 ch0 z (ach P) (ach P) (ach P) = { R with w1 := z } := by
    intro z
    subst hR
    rfl
  have hd : ∀ a, cf (dec P (cfg P).ic 1 (upd2 w1 i (coord 1 (labelIdx L) hk) a i)) (labelIdx L) =
      ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK a : 𝔽ˣ) : 𝔽) := by
    intro a
    rw [cf_dec_U 1 _ _ hk hK]
    unfold upd2
    rw [Function.update_self]
    exact congrArg (fun z => ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK z : 𝔽ˣ) : 𝔽))
      (Function.update_self (β := fun k => Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 1).get k - 1 + 1))
        (coord 1 (labelIdx L) hk) a (w1 i))
  have hev : ∀ a, upd2 w1 i (coord 1 (labelIdx L) hk) a ∈
      {w1 | badN C L w (mkR cfg P x w0 ch0 w1 (ach P) (ach P) (ach P))} →
      ∃ F G : 𝔼[X], heldPair P (E C R i) L = some (F, G) ∧
        ¬ Accepts (cfg P).ic (val (cfg P).ic F) F
          (holderCheckpoint ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK a : 𝔽ˣ) : 𝔽) F G)
          (some key_w) := by
    intro a ha
    obtain ⟨_, F, G, h1, h2⟩ := ha
    rw [htr] at h1 h2
    rw [hi] at h1 h2
    rw [heldPair_congr (P := P) (E_base_w1 (C := C) R _ _)] at h1
    rw [storedKey_congr (P := P) (c := cfg P) (E_base_w1 (C := C) R _ w), hkw] at h2
    refine ⟨F, G, h1, ?_⟩
    rw [← hd]
    exact h2
  rcases hheld : heldPair P (E C R i) L with _ | ⟨F, G⟩
  · refine le_trans (MeasureTheory.measure_mono (t := (∅ : Set _)) fun a ha => ?_)
      (by simp)
    obtain ⟨F, G, h1, _⟩ := hev a ha
    rw [hheld] at h1
    cases h1
  set kn := norm (cfg P).ic (some key_w) with hkn
  set S := Finset.univ.filter fun a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 1).get (coord 1 (labelIdx L) hk) - 1 + 1) =>
    F.eval kn.1 ≠ kn.2.1 ∧
      algebraMap 𝔽 𝔼 ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK a : 𝔽ˣ) : 𝔽) *
        (F.eval kn.1 - kn.2.1) = kn.2.2 - G.eval kn.1 with hS
  have h1 : S.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨_, ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨_, _, hb2⟩ := Finset.mem_filter.1 hb
    have e := mul_right_cancel₀ (sub_ne_zero.2 ha1) (ha2.trans hb2.symm)
    have e' := (algebraMap 𝔽 𝔼).injective e
    exact (eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK).injective (Units.ext e')
  have h2 : Fintype.card 𝔽ˣ ≤
      Fintype.card (Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 1).get (coord 1 (labelIdx L) hk) - 1 + 1)) :=
    le_of_eq (Fintype.card_congr (eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK)).symm
  refine le_trans (uniform_prob_le _ S 1 (Fintype.card 𝔽ˣ) (fun a ha => ?_) h1 h2) (by simp)
  obtain ⟨F', G', e, hacc⟩ := hev a ha
  rw [hheld] at e
  cases e
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have hd0 : ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK a : 𝔽ˣ) : 𝔽) ≠ 0 := Units.ne_zero _
  set d : 𝔽 := ((eqU (I := (cfg P).ic) 1 (labelIdx L) hk hK a : 𝔽ˣ) : 𝔽) with hdd
  have hdeg := heldPair_deg P _ L F G hheld
  have hcp : CpValid (cfg P).ic (holderCheckpoint d F G) :=
    ⟨hd0, le_trans (natDegree_add_le _ _)
      (max_le (le_trans (natDegree_C_mul_le _ _) hdeg.1) hdeg.2)⟩
  have hcand : CandValid (cfg P).ic (val (cfg P).ic F) F := ⟨hdeg.1, rfl⟩
  have hno : ¬ (F.eval kn.1 = kn.2.1 ∨
      (holderCheckpoint d F G).2.eval kn.1 ≠ algebraMap 𝔽 𝔼 d * kn.2.1 + kn.2.2) :=
    fun h => hacc ⟨hcand, hcp, h⟩
  rw [not_or, not_not] at hno
  refine ⟨hno.1, ?_⟩
  have e2 := hno.2
  simp only [holderCheckpoint, eval_add, eval_mul, eval_C] at e2
  linear_combination e2

theorem nonrep_prob (hv : P.Valid) (L : Label P.n P.t) (w : Fin P.n) :
    (Dist cfg P C x A B).toOuterMeasure {q | badN C L w q.1} ≤
      ((Fintype.card 𝔽ˣ : ℝ≥0∞))⁻¹ := by
  have key := fun w0 ch0 => nonrep_key (cfg := cfg) (C := C) x hv L w w0 ch0
  unfold Dist
  refine toOuterMeasure_bind_le _ _ _ _ fun s0 _ => ?_
  refine toOuterMeasure_bind_le _ _ _ _ fun w0 _ => ?_
  let R0 : Run (𝔼 := 𝔼) cfg P := mkR cfg P x w0 (ach P) (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P) (ach P)
  let X : AdvChoice P (WMsg 𝔽 𝔼) × A.σ → (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) →
      PMF (Run (𝔼 := 𝔼) cfg P × A.σ) := fun p0 w1 =>
    (((A.step 1 p0.2 (obsOf cfg P C 1 (S1 C (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)))
          (raw P w1))).bind fun p1 =>
        (A.step 2 p1.2 (obsOf cfg P C 2
          (S2 C (mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P))) (noc P))).map fun p2 =>
          (mkR cfg P x w0 p0.1 w1 p1.1 p2.1 (ach P), p2.2)).bind (recTail cfg P C B))
  have hX : (fun w1 => fullTail cfg P C x A B s0 w0 w1) = fun w1 =>
      (A.step 0 s0 (obsOf cfg P C 0 (S0 R0) (raw P w0))).bind fun p0 => X p0 w1 := by
    funext w1
    unfold fullTail shareTail
    rw [PMF.bind_bind]
    have e := obs0_congr (C := C) (mkR cfg P x w0 (ach P) w1 (ach P) (ach P) (ach P)) R0 rfl rfl
    exact congrArg (fun o => (A.step 0 s0 o).bind fun p0 => X p0 w1) e
  rw [hX, PMF.bind_comm]
  refine toOuterMeasure_bind_le _ _ _ _ fun p0 _ => ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine le_trans (ENNReal.tsum_le_tsum (g := fun w1 => (U1 cfg P) w1 *
    Set.indicator {w1 | badN C L w (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))}
      (fun _ => (1 : ℝ≥0∞)) w1) fun w1 => mul_le_mul_right ?_ _) ?_
  · by_cases h : badN C L w (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))
    · rw [Set.indicator_of_mem (show w1 ∈ {w1 | badN C L w
        (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))} from h)]
      refine le_trans (MeasureTheory.measure_mono (Set.subset_univ _)) (le_of_eq ?_)
      rw [PMF.toOuterMeasure_apply_eq_one_iff]
      exact Set.subset_univ _
    · rw [Set.indicator_of_notMem (show w1 ∉ {w1 | badN C L w
        (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))} from h)]
      refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_)
      rw [Set.disjoint_left]
      intro q hq hbad
      apply h
      have hs : q.1.x = x ∧ q.1.w0 = w0 ∧ q.1.ch0 = p0.1 ∧ q.1.w1 = w1 := by
        simp only [X, recTail, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
        obtain ⟨r, ⟨p1, _, p2, _, rfl⟩, ch3, _, rfl⟩ := hq
        exact ⟨rfl, rfl, rfl, rfl⟩
      exact badN_congr L w q.1 _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hbad
  · refine le_trans (le_of_eq ?_) (key w0 p0.1)
    rw [PMF.toOuterMeasure_apply]
    congr 1
    funext w1
    by_cases h : w1 ∈ {w1 | badN C L w (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-! ### Unforgeability -/

section Views

variable (R : Run (𝔼 := 𝔼) cfg P) (i : Fin P.n)

theorem SV1_coins0 : (SV1 C R i).coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i) := rfl
theorem SV1_coins1 : (SV1 C R i).coinsAt 1 = dec P (cfg P).ic 1 (R.w1 i) := rfl
theorem SV2_coins0 : (SV2 C R i).coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i) := rfl
theorem SV2_coins1 : (SV2 C R i).coinsAt 1 = dec P (cfg P).ic 1 (R.w1 i) := rfl
theorem SV3_coins0 : (SV3 C R i).coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i) := rfl
theorem SV3_coins1 : (SV3 C R i).coinsAt 1 = dec P (cfg P).ic 1 (R.w1 i) := rfl

theorem SV1_input : (SV1 C R i).input = (inp R i).map List.ofFn := rfl
theorem SV2_input : (SV2 C R i).input = (inp R i).map List.ofFn := rfl
theorem SV3_input : (SV3 C R i).input = (inp R i).map List.ofFn := rfl

variable (L : Label P.n P.t) (w s : Fin P.n)
  (a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get (kA (𝔼 := 𝔼) cfg L w) - 1 + 1))

theorem inp_upd : inp (updA R L w s a) = inp R := by
  have e : (updA R L w s a).x = R.x := by unfold updA; rfl
  unfold inp
  rw [e]

theorem w1_upd : (updA R L w s a).w1 = R.w1 := by unfold updA; rfl

theorem SV1_input_upd : (SV1 C (updA R L w s a) i).input = (SV1 C R i).input := by
  rw [SV1_input, SV1_input, inp_upd]
theorem SV2_input_upd : (SV2 C (updA R L w s a) i).input = (SV2 C R i).input := by
  rw [SV2_input, SV2_input, inp_upd]
theorem SV3_input_upd : (SV3 C (updA R L w s a) i).input = (SV3 C R i).input := by
  rw [SV3_input, SV3_input, inp_upd]
theorem SV1_coins1_upd :
    (SV1 C (updA R L w s a) i).coinsAt 1 = (SV1 C R i).coinsAt 1 := by
  rw [SV1_coins1, SV1_coins1, w1_upd]
theorem SV2_coins1_upd :
    (SV2 C (updA R L w s a) i).coinsAt 1 = (SV2 C R i).coinsAt 1 := by
  rw [SV2_coins1, SV2_coins1, w1_upd]
theorem SV3_coins1_upd :
    (SV3 C (updA R L w s a) i).coinsAt 1 = (SV3 C R i).coinsAt 1 := by
  rw [SV3_coins1, SV3_coins1, w1_upd]

end Views

section Unforge

variable (R : Run (𝔼 := 𝔼) cfg P) (L : Label P.n P.t) (w s : Fin P.n)
  (a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get (kA (𝔼 := 𝔼) cfg L w) - 1 + 1))

theorem updA_core (hv : P.Valid) (v v' : WView 𝔽 𝔼) (i : Fin P.n) (hin : v.input = v'.input)
    (h0 : v.coinsAt 0 = dec P (cfg P).ic 0 ((updA R L w s a).w0 i))
    (h0' : v'.coinsAt 0 = dec P (cfg P).ic 0 (R.w0 i))
    (h1 : v.coinsAt 1 = v'.coinsAt 1)
    (hh : heldPair P v = heldPair P (E C (updA R L w s a) i))
    (hh' : heldPair P v' = heldPair P (E C R i)) : Core P (cfg P) v v' := by
  obtain ⟨a1, a2, a3, a4⟩ := updA_data R L w s a v v' i hin h0 h0'
  exact ⟨hin, a1, a2, a3, a4, by rw [hh, hh', updA_held R L w s a hv i], h1⟩

theorem upd_bc0 : (T0 C (updA R L w s a)).bcast = (T0 C R).bcast := by
  funext i
  have h : ∀ R' : Run (𝔼 := 𝔼) cfg P, ((Pr (𝔼 := 𝔼) cfg).send P i 0 (S0 R' i) (raw P R'.w0 i)).2 = [] :=
    fun R' => congrArg Prod.snd (sendFrom0 (cfg P) _ i)
  change capped (Pr cfg) P (if i ∈ C then (updA R L w s a).ch0.2 i
      else some ((Pr (𝔼 := 𝔼) cfg).send P i 0 (S0 (updA R L w s a) i)
        (raw P (updA R L w s a).w0 i)).2) =
    capped (Pr cfg) P (if i ∈ C then R.ch0.2 i
      else some ((Pr (𝔼 := 𝔼) cfg).send P i 0 (S0 R i) (raw P R.w0 i)).2)
  rw [h, h]
  rfl

theorem upd_r1 (hv : P.Valid) (i : Fin P.n) :
    r1Bc P (cfg P) (SV1 C (updA R L w s a) i) i = r1Bc P (cfg P) (SV1 C R i) i := by
  refine core_r1 (updA_core (C := C) R L w s a hv _ _ i ?_ ?_ ?_ ?_ ?_ ?_) i
  · exact SV1_input_upd R i L w s a
  · exact SV1_coins0 _ i
  · exact SV1_coins0 _ i
  · exact SV1_coins1_upd R i L w s a
  · exact heldPair_congr (base1 C _ i)
  · exact heldPair_congr (base1 C R i)

theorem upd_bc1 (hv : P.Valid) : (T1 C (updA R L w s a)).bcast = (T1 C R).bcast := by
  funext i
  rw [T1_bc, T1_bc, upd_r1 R L w s a hv]
  rfl

theorem upd_r2 (hv : P.Valid) (i : Fin P.n) :
    r2Bc P (cfg P) (SV2 C (updA R L w s a) i) i = r2Bc P (cfg P) (SV2 C R i) i := by
  refine core_r2 (updA_core (C := C) R L w s a hv _ _ i ?_ ?_ ?_ ?_ ?_ ?_) (fun j => ?_) i
  · exact SV2_input_upd R i L w s a
  · exact SV2_coins0 _ i
  · exact SV2_coins0 _ i
  · exact SV2_coins1_upd R i L w s a
  · exact heldPair_congr (base2 C _ i)
  · exact heldPair_congr (base2 C R i)
  · change (List.ofFn (T1 C (updA R L w s a)).bcast).getD j none =
      (List.ofFn (T1 C R).bcast).getD j none
    rw [upd_bc1 R L w s a hv]

theorem upd_bc2 (hv : P.Valid) : (T2 C (updA R L w s a)).bcast = (T2 C R).bcast := by
  funext i
  rw [T2_bc, T2_bc, upd_r2 R L w s a hv]
  rfl

theorem upd_r3 (hv : P.Valid) (hlate : ∀ e : EarlyLabel P.n, e.toLabel ≠ L) (i : Fin P.n) :
    Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C (updA R L w s a) i))) ::
        openingOf P (cfg P) (SV3 C (updA R L w s a) i) i =
      Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C R i))) ::
        openingOf P (cfg P) (SV3 C R i) i := by
  have hcore : Core P (cfg P) (SV3 C (updA R L w s a) i) (SV3 C R i) := by
    refine updA_core (C := C) R L w s a hv _ _ i ?_ ?_ ?_ ?_ ?_ ?_
    · exact SV3_input_upd R i L w s a
    · exact SV3_coins0 _ i
    · exact SV3_coins0 _ i
    · exact SV3_coins1_upd R i L w s a
    · exact heldPair_congr (base3 C _ i)
    · exact heldPair_congr (base3 C R i)
  have hbc : (SV3 C (updA R L w s a) i).bc = (SV3 C R i).bc := by
    change [List.ofFn (T0 C (updA R L w s a)).bcast, List.ofFn (T1 C (updA R L w s a)).bcast,
        List.ofFn (T2 C (updA R L w s a)).bcast] =
      [List.ofFn (T0 C R).bcast, List.ofFn (T1 C R).bcast, List.ofFn (T2 C R).bcast]
    rw [upd_bc0, upd_bc1 R L w s a hv, upd_bc2 R L w s a hv]
  have htr : transcript P (SV3 C (updA R L w s a) i) = transcript P (SV3 C R i) := by
    unfold transcript WView.bcFrom
    rw [hbc]
  have hvk : vkVec P (cfg P) (SV3 C (updA R L w s a) i) = vkVec P (cfg P) (SV3 C R i) := by
    have hk : ∀ e : EarlyLabel P.n, storedKey P (cfg P) (SV3 C (updA R L w s a) i) e.toLabel =
        storedKey P (cfg P) (SV3 C R i) e.toLabel :=
      fun e => updA_key (C := C) R L w s a hv i e.toLabel (hlate e)
    funext idx
    have key : ∀ (c : Prop) [Decidable c] (u v : Fin P.n),
        storedKey P (cfg P) (SV3 C (updA R L w s a) i) (if c then Label.S u v else Label.Q u v) =
          storedKey P (cfg P) (SV3 C R i) (if c then Label.S u v else Label.Q u v) := by
      intro c _ u v
      split_ifs
      · exact hk (.S u v)
      · exact hk (.Q u v)
    simp only [vkVec, key]
  rw [hvk, core_open hcore htr]

end Unforge

/-- The four broadcast vectors; the last one is blanked when `l` is false. -/
noncomputable def view4 (C : Finset (Fin P.n)) (l : Bool) (R : Run (𝔼 := 𝔼) cfg P) :
    (Fin P.n → Option (WMsg 𝔽 𝔼)) × (Fin P.n → Option (WMsg 𝔽 𝔼)) ×
      (Fin P.n → Option (WMsg 𝔽 𝔼)) :=
  ((T1 C R).bcast, (T2 C R).bcast, if l then (T3 C R).bcast else fun _ => none)

theorem inv_tail (hv : P.Valid) (L : Label P.n P.t) (w s : Fin P.n) (hw : w ∉ C) (l : Bool)
    (hl : l = true → ∀ e : EarlyLabel P.n, e.toLabel ≠ L) (s0 : A.σ)
    (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1)
    (a : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get (kA (𝔼 := 𝔼) cfg L w) - 1 + 1)) :
    (fullTail cfg P C x A B s0 (upd2 w0 s (kA cfg L w) a) w1).map
        (fun q => view4 C l q.1) =
      (fullTail cfg P C x A B s0 w0 w1).map (fun q => view4 C l q.1) := by
  set w0' := upd2 w0 s (kA cfg L w) a with hw0'
  unfold fullTail shareTail
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  have h0 := updA_obs0 (C := C) (mkR cfg P x w0 (ach P) w1 (ach P) (ach P) (ach P)) L w s a hw
  change obsOf cfg P C 0 (S0 (mkR cfg P x w0' (ach P) w1 (ach P) (ach P) (ach P))) (raw P w0') =
    obsOf cfg P C 0 (S0 (mkR cfg P x w0 (ach P) w1 (ach P) (ach P) (ach P))) (raw P w0) at h0
  rw [h0]
  refine congrArg _ (funext fun p0 => ?_)
  have h1 : obsOf cfg P C 1 (S1 C (mkR cfg P x w0' p0.1 w1 (ach P) (ach P) (ach P))) (raw P w1) =
      obsOf cfg P C 1 (S1 C (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P))) (raw P w1) := by
    have e := fun i => upd_r1 (C := C) (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)) L w s a
      hv i
    change obsOf cfg P C 1 (S1 C (updA (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)) L w s a))
        (raw P (updA (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)) L w s a).w1) =
      obsOf cfg P C 1 (S1 C (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)))
        (raw P (mkR cfg P x w0 p0.1 w1 (ach P) (ach P) (ach P)).w1)
    rw [obs1_eq, obs1_eq]
    simp only [e]
  rw [h1]
  refine congrArg _ (funext fun p1 => ?_)
  have h2 : obsOf cfg P C 2 (S2 C (mkR cfg P x w0' p0.1 w1 p1.1 (ach P) (ach P))) (noc P) =
      obsOf cfg P C 2 (S2 C (mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P))) (noc P) := by
    have e := fun i => upd_r2 (C := C) (mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P)) L w s a hv i
    change obsOf cfg P C 2 (S2 C (updA (mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P)) L w s a))
        (noc P) =
      obsOf cfg P C 2 (S2 C (mkR cfg P x w0 p0.1 w1 p1.1 (ach P) (ach P))) (noc P)
    rw [obs2_eq, obs2_eq]
    simp only [e]
  rw [h2]
  refine congrArg _ (funext fun p2 => ?_)
  set R : Run (𝔼 := 𝔼) cfg P := mkR cfg P x w0 p0.1 w1 p1.1 p2.1 (ach P) with hR
  have eR : mkR cfg P x w0' p0.1 w1 p1.1 p2.1 (ach P) = updA R L w s a := rfl
  rw [eR]
  unfold recTail
  simp only [PMF.map_comp, Function.comp_def]
  have b1 : ∀ ch3, (T1 C { updA R L w s a with ch3 := ch3 }).bcast =
      (T1 C { R with ch3 := ch3 }).bcast :=
    fun ch3 => upd_bc1 (C := C) R L w s a hv
  have b2 : ∀ ch3, (T2 C { updA R L w s a with ch3 := ch3 }).bcast =
      (T2 C { R with ch3 := ch3 }).bcast :=
    fun ch3 => upd_bc2 (C := C) R L w s a hv
  cases l with
  | false =>
    have e : ∀ (R' : Run (𝔼 := 𝔼) cfg P) (ch3 : AdvChoice P (WMsg 𝔽 𝔼)),
        view4 C false { R' with ch3 := ch3 } =
          ((T1 C R').bcast, (T2 C R').bcast, fun _ => none) := fun _ _ => rfl
    simp only [e]
    rw [upd_bc1 R L w s a hv, upd_bc2 R L w s a hv]
    exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  | true =>
    have h3 : obsOf cfg P C 3 (S3 C (updA R L w s a)) (noc P) =
        obsOf cfg P C 3 (S3 C R) (noc P) := by
      have e := fun i => upd_r3 (C := C) R L w s a hv (hl rfl) i
      rw [obs3_eq, obs3_eq]
      simp only [e]
    change PMF.map _ (B p2.2 (obsOf cfg P C 3 (S3 C (updA R L w s a)) (noc P))) = _
    rw [h3]
    refine congrArg (fun f => PMF.map f _) (funext fun ch3 => ?_)
    have b3 : (T3 C { updA R L w s a with ch3 := ch3 }).bcast =
        (T3 C { R with ch3 := ch3 }).bcast := by
      funext i
      have e : (T3 C { updA R L w s a with ch3 := ch3 }).bcast i =
          capped (Pr cfg) P (if i ∈ C then ch3.2 i else
            some (Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C (updA R L w s a) i))) ::
              openingOf P (cfg P) (SV3 C (updA R L w s a) i) i)) := rfl
      have e' : (T3 C { R with ch3 := ch3 }).bcast i =
          capped (Pr cfg) P (if i ∈ C then ch3.2 i else
            some (Item.vk (List.ofFn (vkVec P (cfg P) (SV3 C R i))) ::
              openingOf P (cfg P) (SV3 C R i) i)) := rfl
      rw [e, e', upd_r3 R L w s a hv (hl rfl)]
    unfold view4
    rw [b1, b2, b3]

theorem unforge_prob (hv : P.Valid) (hadm : CfgAdm cfg P) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (w : Fin P.n) (hw : w ∉ C) :
    (Dist cfg P C x A B).toOuterMeasure {q | badU C L w q.1} ≤
      ((cfg P).ic.δ : ℝ≥0∞) / ((cfg P).ic.A.card : ℝ≥0∞) := by
  set s := lsender P.dealer L with hsd
  by_cases hs : s ∈ C
  · refine le_trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_)) zero_le
    rw [Set.disjoint_left]
    intro q _ hq
    exact hq.1 hs
  set l : Bool := decide (∀ e : EarlyLabel P.n, e.toLabel ≠ L) with hl
  obtain ⟨hk, hK⟩ := kA_kind (P := P) L w
  have hAne : (cfg P).ic.A.Nonempty := ⟨_, hadm.1.α0_mem⟩
  unfold Dist
  refine toOuterMeasure_bind_le _ _ _ _ fun s0 _ => ?_
  set kk := kA (𝔼 := 𝔼) cfg L w with hkk
  refine prob_resample_invariant (U0 cfg P) (PMF.uniformOfFintype
      (Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get kk - 1 + 1))) (fun w0 a => upd2 w0 s kk a) ?_
    (fun w0 => (U1 cfg P).bind fun w1 => fullTail cfg P C x A B s0 w0 w1)
    (fun q => view4 C l q.1) _
    (fun w0 a y => ∃ x' : Fin P.h → 𝔼, ∃ Q : 𝔼[X],
      ((∃ e : EarlyLabel P.n, e.toLabel = L ∧
          pick (readCand P L) (y.2.1 (lholder P.dealer L)) = some (some (x', Q))) ∨
        ((∀ e : EarlyLabel P.n, e.toLabel ≠ L) ∧
          pick (readLate P L) ((y.2.2 (lholder P.dealer L)).bind parseOpening) = some (x', Q))) ∧
      Q.natDegree ≤ dlt P ∧
      Q ≠ icF P (cfg P) (SV0 (mkR cfg P x w0 (ach P) (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P)
        (ach P)) s) L ∧
      Q.eval (algebraMap 𝔽 𝔼 ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽)) =
        (icF P (cfg P) (SV0 (mkR cfg P x w0 (ach P) (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P)
          (ach P)) s) L).eval
          (algebraMap 𝔽 𝔼 ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽)))
    _ ?_ ?_ ?_
  · exact uniform_resample2 (n := P.n)
      (D := fun k : Fin (Mods (𝔼 := 𝔼) P (cfg P).ic 0).length =>
        Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get k - 1 + 1)) s kk
  · intro w0 a
    simp only [PMF.map_bind]
    refine congrArg _ (funext fun w1 => ?_)
    exact inv_tail x A B hv L w s hw l (fun h => of_decide_eq_true h) s0 w0 w1 a
  · intro w0 a q hq hbad
    simp only [PMF.mem_support_bind_iff] at hq
    obtain ⟨w1, _, hq⟩ := hq
    obtain ⟨hx, h0, h1⟩ := fullTail_support cfg P C x A B s0 _ w1 q hq
    obtain ⟨_, hchat, x', Q, cp, hcand, hcp, hacc, hne⟩ := hbad
    set R := q.1 with hR
    refine ⟨x', Q, ?_, ?_⟩
    · rcases hcand with ⟨e, he, h⟩ | ⟨h, h'⟩
      · refine Or.inl ⟨e, he, ?_⟩
        change pick (readCand P e.toLabel) ((E C R P.dealer).bcFrom 2
          (lholder P.dealer (e.toLabel : Label P.n P.t))) = _ at h
        rw [he, E_bc2] at h
        exact h
      · refine Or.inr ⟨h, ?_⟩
        have hlt : l = true := decide_eq_true h
        change pick (readLate P L) (((T3 C R).bcast (lholder P.dealer L)).bind parseOpening) = _
          at h'
        simp only [view4, hlt, if_true]
        exact h'
    have hFeq : icF P (cfg P) (E C R s) L = icF P (cfg P) (SV0 (mkR cfg P x w0 (ach P)
        (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P) (ach P)) s) L := by
      have := (updA_data (mkR cfg P x w0 (ach P) (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P)
        (ach P)) L w s a (E C R s) (SV0 (mkR cfg P x w0 (ach P)
        (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P) (ach P)) s) s ?_ ?_ rfl).2.2.1
      · exact congrFun this L
      · rw [E_input]
        change (inp R s).map List.ofFn = _
        unfold inp
        rw [hx]
        rfl
      · rw [E_coins0, h0]
        rfl
    have hα : icAlpha P (E C R s) L w =
        ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽) := by
      have e : offIC P L + 2 * (dlt P + 1) + w.val = offIC P L + (2 * (dlt P + 1) + w.val) := by
        omega
      unfold icAlpha
      rw [E_coins0, h0, e, cf_dec_A 0 _ _ hk hK hAne]
      unfold upd2
      rw [Function.update_self]
      exact congrArg (fun z => ((eqA (I := (cfg P).ic) 0 _ hk hK hAne z : (cfg P).ic.A) : 𝔽))
        (Function.update_self (β := fun k => Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get k - 1 + 1))
          kk a (w0 s))
    have hkey := storedKey_honest (C := C) (R := R) hv hadm L hL hs w
    have hheld := heldPair_honest (C := C) (R := R) hv hadm L hL hs
    rw [← hsd] at hkey hheld
    rw [hkey, hα] at hacc
    obtain ⟨hcv, hcpv, hor⟩ := hacc
    have hdegF := icF_deg s L hadm.1.h_pos (E C R s) (cfg P)
    have hdegG := icG_deg L (E C R s)
    -- the sender finished with `ok`
    have hok : cp.2 = Polynomial.C (algebraMap 𝔽 𝔼 cp.1) * icF P (cfg P) (E C R s) L +
        icG P (E C R s) L := by
      unfold chat at hchat
      rw [transcript_E, hcp] at hchat
      simp only at hchat
      unfold senderFinish at hchat
      split_ifs at hchat with h
      · exact h.2
      · exact absurd trivial hchat
    have hnorm : norm (cfg P).ic (some (senderKey (𝔼 := 𝔼)
        ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽)
        (icF P (cfg P) (E C R s) L) (icG P (E C R s) L))) =
        senderKey ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽)
          (icF P (cfg P) (E C R s) L) (icG P (E C R s) L) := by
      unfold norm
      simp only
      rw [if_pos]
      exact ⟨_, Subtype.coe_prop _, rfl⟩
    rw [hnorm] at hor
    unfold senderKey at hor
    simp only at hor
    refine ⟨hcv.1, ?_, ?_⟩
    · intro e
      apply hne
      rw [← hcv.2, e, ← hFeq]
      exact val_icF _ _ hadm.1.β_inj L
    · rw [← hFeq]
      rcases hor with h | h
      · exact h
      · refine absurd ?_ h
        rw [hok]
        simp only [eval_add, eval_mul, eval_C]
  · intro w0 y
    set F := icF P (cfg P) (SV0 (mkR cfg P x w0 (ach P) (fun _ _ => ⟨0, by omega⟩) (ach P) (ach P)
      (ach P)) s) L with hF
    have hFd : F.natDegree ≤ dlt P := icF_deg s L hadm.1.h_pos _ (cfg P)
    -- the candidate is determined by the broadcasts
    have uniq : ∀ (x1 x2 : Fin P.h → 𝔼) (Q1 Q2 : 𝔼[X]),
        ((∃ e : EarlyLabel P.n, e.toLabel = L ∧
            pick (readCand P L) (y.2.1 (lholder P.dealer L)) = some (some (x1, Q1))) ∨
          ((∀ e : EarlyLabel P.n, e.toLabel ≠ L) ∧
            pick (readLate P L) ((y.2.2 (lholder P.dealer L)).bind parseOpening)
              = some (x1, Q1))) →
        ((∃ e : EarlyLabel P.n, e.toLabel = L ∧
            pick (readCand P L) (y.2.1 (lholder P.dealer L)) = some (some (x2, Q2))) ∨
          ((∀ e : EarlyLabel P.n, e.toLabel ≠ L) ∧
            pick (readLate P L) ((y.2.2 (lholder P.dealer L)).bind parseOpening)
              = some (x2, Q2))) → Q1 = Q2 := by
      rintro x1 x2 Q1 Q2 (⟨e1, he1, h1⟩ | ⟨n1, h1⟩) (⟨e2, he2, h2⟩ | ⟨n2, h2⟩)
      · rw [h1] at h2; cases h2; rfl
      · exact absurd he1 (n2 e1)
      · exact absurd he2 (n1 e2)
      · rw [h1] at h2; cases h2; rfl
    by_cases hex : ∃ x' : Fin P.h → 𝔼, ∃ Q : 𝔼[X],
        ((∃ e : EarlyLabel P.n, e.toLabel = L ∧
            pick (readCand P L) (y.2.1 (lholder P.dealer L)) = some (some (x', Q))) ∨
          ((∀ e : EarlyLabel P.n, e.toLabel ≠ L) ∧
            pick (readLate P L) ((y.2.2 (lholder P.dealer L)).bind parseOpening) = some (x', Q))) ∧
        Q.natDegree ≤ dlt P ∧ Q ≠ F
    swap
    · refine le_trans (MeasureTheory.measure_mono (t := (∅ : Set _)) fun a ha => ?_) (by simp)
      obtain ⟨x', Q, h1, h2, h3, _⟩ := ha
      exact hex ⟨x', Q, h1, h2, h3⟩
    obtain ⟨x1, Q1, h1, hd1, hne1⟩ := hex
    set pt : Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get kk - 1 + 1) → 𝔼 := fun a =>
      algebraMap 𝔽 𝔼 ((eqA (I := (cfg P).ic) 0 _ hk hK hAne a : (cfg P).ic.A) : 𝔽) with hpt
    set S := Finset.univ.filter fun a => Q1.eval (pt a) = F.eval (pt a) with hS
    have hinj : Function.Injective pt := by
      intro a b h
      have h' := (algebraMap 𝔽 𝔼).injective h
      exact (eqA (𝔼 := 𝔼) (I := (cfg P).ic) 0 _ hk hK hAne).injective (Subtype.ext h')
    have hcard : S.card ≤ (cfg P).ic.δ := by
      have hne0 : Q1 - F ≠ 0 := sub_ne_zero.2 hne1
      have hsub : S.image pt ⊆ (Q1 - F).roots.toFinset := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        rw [Multiset.mem_toFinset, mem_roots hne0]
        change eval (pt a) (Q1 - F) = 0
        rw [eval_sub, (Finset.mem_filter.1 ha).2, sub_self]
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at this
      refine le_trans this (le_trans (Multiset.toFinset_card_le _)
        (le_trans (card_roots' _) ?_))
      exact le_trans (natDegree_sub_le _ _) (max_le hd1 hFd)
    have hA : (cfg P).ic.A.card ≤
        Fintype.card (Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get kk - 1 + 1)) := by
      have := Fintype.card_congr (eqA (𝔼 := 𝔼) (I := (cfg P).ic) 0 _ hk hK hAne)
      rw [Fintype.card_coe] at this
      exact this.symm.le
    refine uniform_prob_le _ S _ _ (fun a ha => ?_) hcard hA
    obtain ⟨x', Q, h2, _, _, h3⟩ := ha
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [uniq x1 x' Q1 Q h1 h2]
    exact h3

/-! ### The union bound -/

noncomputable def tableSet (P : Params) : Finset (Label P.n P.t) :=
  let I : Finset (Fin P.n) := Finset.univ.erase P.dealer
  ((I ×ˢ (Finset.univ : Finset (Fin (P.t + 1)))).image fun p => Label.W p.1 p.2) ∪
    (I.offDiag.image fun p => Label.S p.1 p.2) ∪
    (I.offDiag.image fun p => Label.Q p.1 p.2) ∪
    (I.offDiag.image fun p => Label.R p.1 p.2)

theorem mem_tableSet (L : Label P.n P.t) (h : IsTable P.dealer L) : L ∈ tableSet P := by
  unfold tableSet
  cases L with
  | W i l =>
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl ⟨(i, l), by simpa [IsTable] using h, rfl⟩))
  | S i j =>
    simp only [Finset.mem_union, Finset.mem_image]
    refine Or.inl (Or.inl (Or.inr ⟨(i, j), ?_, rfl⟩))
    simpa [Finset.mem_offDiag, IsTable] using h
  | Q i j =>
    simp only [Finset.mem_union, Finset.mem_image]
    refine Or.inl (Or.inr ⟨(i, j), ?_, rfl⟩)
    simpa [Finset.mem_offDiag, IsTable] using h
  | R i j =>
    simp only [Finset.mem_union, Finset.mem_image]
    refine Or.inr ⟨(i, j), ?_, rfl⟩
    simpa [Finset.mem_offDiag, IsTable] using h

theorem card_tableSet : (tableSet P).card ≤ Mlabels P.n P.t := by
  unfold tableSet Mlabels
  set I : Finset (Fin P.n) := Finset.univ.erase P.dealer with hI
  have hIc : I.card = P.n - 1 := by
    rw [hI, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hoff : I.offDiag.card = (P.n - 1) * (P.n - 2) := by
    rw [Finset.offDiag_card, hIc, show P.n - 2 = P.n - 1 - 1 by omega,
      Nat.mul_sub (P.n - 1) (P.n - 1) 1, Nat.mul_one]
  have hW : (I ×ˢ (Finset.univ : Finset (Fin (P.t + 1)))).card = (P.n - 1) * (P.t + 1) := by
    rw [Finset.card_product, hIc, Finset.card_univ, Fintype.card_fin]
  refine le_trans (Finset.card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le_trans Finset.card_image_le hW.le) (le_trans Finset.card_image_le hoff.le))
    (le_trans Finset.card_image_le hoff.le)) (le_trans Finset.card_image_le hoff.le)) ?_
  rw [mul_assoc]
  omega

theorem good_prob (hv : P.Valid) (hadm : CfgAdm cfg P) :
    (Dist cfg P C x A B).toOuterMeasure {q | ¬ Good C q.1} ≤ epsWSS cfg P := by
  set b : ℝ≥0∞ := ((Fintype.card 𝔽ˣ : ℝ≥0∞))⁻¹ +
    ((cfg P).ic.δ : ℝ≥0∞) / ((cfg P).ic.A.card : ℝ≥0∞) with hb
  set T := (tableSet P).filter fun L => IsTable P.dealer L with hT
  set H := Finset.univ.filter fun w : Fin P.n => w ∉ C with hH
  have h1 : (Dist cfg P C x A B).toOuterMeasure {q | ¬ Good C q.1} ≤
      (Dist cfg P C x A B).toOuterMeasure
        (⋃ L ∈ T, ⋃ w ∈ H, ({q | badN C L w q.1} ∪ {q | badU C L w q.1})) := by
    refine MeasureTheory.measure_mono fun q hq => ?_
    by_contra hcon
    apply hq
    refine good_of_not_bad _ fun L hL w hw => ?_
    have hLT : L ∈ T := Finset.mem_filter.2 ⟨mem_tableSet L hL, hL⟩
    have hwH : w ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
    constructor
    · intro h
      exact hcon (Set.mem_biUnion hLT (Set.mem_biUnion hwH (Or.inl h)))
    · intro h
      exact hcon (Set.mem_biUnion hLT (Set.mem_biUnion hwH (Or.inr h)))
  have h2 : ∀ L ∈ T, ∀ w ∈ H, (Dist cfg P C x A B).toOuterMeasure
      ({q | badN C L w q.1} ∪ {q | badU C L w q.1}) ≤ b := by
    intro L hL w hw
    refine le_trans (MeasureTheory.measure_union_le _ _) ?_
    exact add_le_add (nonrep_prob x A B hv L w)
      (unforge_prob x A B hv hadm L (Finset.mem_filter.1 hL).2 w (Finset.mem_filter.1 hw).2)
  have h3 : (Dist cfg P C x A B).toOuterMeasure
      (⋃ L ∈ T, ⋃ w ∈ H, ({q | badN C L w q.1} ∪ {q | badU C L w q.1})) ≤
      (Mlabels P.n P.t : ℝ≥0∞) * ((P.n : ℝ≥0∞) * b) := by
    refine le_trans (toOuterMeasure_union_finset _ T _) ?_
    refine le_trans (Finset.sum_le_card_nsmul T _ ((P.n : ℝ≥0∞) * b) fun L hL => ?_) ?_
    · refine le_trans (toOuterMeasure_union_finset _ H _) ?_
      refine le_trans (Finset.sum_le_card_nsmul H _ b fun w hw => h2 L hL w hw) ?_
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
    · rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast le_trans (Finset.card_filter_le _ _) card_tableSet
  refine le_trans h1 (le_trans h3 (le_of_eq ?_))
  have e : (Fintype.card 𝔽ˣ : ℝ≥0∞) = (Fintype.card 𝔽 : ℝ≥0∞) - 1 := by
    rw [Fintype.card_units, ENNReal.natCast_sub, Nat.cast_one]
  unfold epsWSS
  rw [hb, e, mul_assoc]

end Prob

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Perfect privacy: a bijection of the round-`0` coins translating the secret. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

section Priv

variable (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (C : Finset (Fin P.n))

/-- `p(X) = ∏_{c ∈ C} (1 − X / a_c)`. -/
noncomputable def pp : 𝔼[X] :=
  ∏ c ∈ C, (1 - Polynomial.C (ptE P (cfg P) c : 𝔼)⁻¹ * X)

noncomputable def pv (i : Fin P.n) : 𝔼 := (pp (𝔼 := 𝔼) cfg P C).eval (ptE P (cfg P) i)

noncomputable def pk (k : ℕ) : 𝔼 := (pp (𝔼 := 𝔼) cfg P C).coeff k

variable (Δ : Fin P.h → 𝔼)

/-- The shift of the message of label `L`. -/
noncomputable def xi : Label P.n P.t → Fin P.h → 𝔼
  | .W i l => fun r => Δ r * pv cfg P C i * pk cfg P C l
  | .S i j => fun r => Δ r * pv cfg P C i * pv cfg P C j
  | .Q i j => fun r => -(Δ r * pv cfg P C i * pv cfg P C j)
  | .R i j => fun r => -(Δ r * pv cfg P C i * pv cfg P C j)

/-- The verifier points of label `L` in the coins `w`. -/
noncomputable def al (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) (v : Fin P.n) : 𝔽 :=
  cf (dec (𝔼 := 𝔼) P (cfg P).ic 0 w) (offIC P L + 2 * (dlt P + 1) + v.val)

noncomputable def ZZ (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) : 𝔼[X] :=
  ∏ γ ∈ C.image (al cfg P w L), (X - Polynomial.C (algebraMap 𝔽 𝔼 γ))

/-- The shift of the sender polynomial `F`. -/
noncomputable def HH (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) : 𝔼[X] :=
  ZZ cfg P C w L * interp (cfg P).ic
    (fun r => xi cfg P C Δ L r / (ZZ cfg P C w L).eval (algebraMap 𝔽 𝔼 ((cfg P).ic.β r)))

noncomputable def dm (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) (L : Label P.n P.t) : 𝔽 :=
  cf (dec (𝔼 := 𝔼) P (cfg P).ic 1 (w1 (lholder P.dealer L))) (labelIdx L)

noncomputable def dlt0 (m : ℕ) : 𝔼 := if h : m < P.h then Δ ⟨m, h⟩ else 0

noncomputable def pvN (j : ℕ) : 𝔼 := if h : j < P.n then pv cfg P C ⟨j, h⟩ else 0

/-- The shift of the round-`0` coin number `m` of party `i`. -/
noncomputable def SH (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) (i : Fin P.n)
    (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (m : ℕ) : 𝔼 :=
  if m < offPad P then
    dlt0 P Δ (m % P.h) * pk cfg P C (m / P.h / (P.t + 1)) * pk cfg P C (m / P.h % (P.t + 1))
  else if m < offPad P + P.n * P.h then
    -(dlt0 P Δ ((m - offPad P) % P.h) * pv cfg P C i * pvN cfg P C ((m - offPad P) / P.h))
  else
    match (allLabels P.n P.t)[(m - (offPad P + P.n * P.h)) / blk P]? with
    | some L =>
        let s := (m - (offPad P + P.n * P.h)) % blk P
        if s < dlt P + 1 then (HH cfg P C Δ w L).coeff s
        else (Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P w1 L))) *
          HH cfg P C Δ w L).coeff (s - (dlt P + 1))
    | none => 0

/-- The translation of one coordinate. -/
noncomputable def trC (k : Fin (Mods (𝔼 := 𝔼) P (cfg P).ic 0).length) (v : 𝔼) :
    Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get k - 1 + 1) ≃
      Fin ((Mods (𝔼 := 𝔼) P (cfg P).ic 0).get k - 1 + 1) :=
  if h : ∃ hk : k.val < (kindsAt P 0).length, (kindsAt P 0)[k.val] = CoinKind.E then
    ((eqE (I := (cfg P).ic) 0 k.val h.choose h.choose_spec).trans (Equiv.addRight v)).trans
      (eqE (I := (cfg P).ic) 0 k.val h.choose h.choose_spec).symm
  else Equiv.refl _

noncomputable def sig (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1)
    (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0 :=
  fun i k => trC cfg P k (SH cfg P C Δ w1 i (w0 i) k.val) (w0 i k)

variable {cfg P C Δ}

theorem trC_not (k : Fin (Mods (𝔼 := 𝔼) P (cfg P).ic 0).length) (v : 𝔼)
    (h : ¬ ∃ hk : k.val < (kindsAt P 0).length, (kindsAt P 0)[k.val] = CoinKind.E) (a) :
    trC cfg P k v a = a := by
  have e : trC cfg P k v = Equiv.refl _ := by
    unfold trC
    exact dif_neg h
  rw [e]
  rfl

theorem sig_A (w1) (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (i : Fin P.n) (m : ℕ)
    (hm : m < (kindsAt P 0).length) (hK : (kindsAt P 0)[m] = CoinKind.A) (d : WCoin 𝔽 𝔼) :
    (dec P (cfg P).ic 0 (sig cfg P C Δ w1 w0 i)).getD m d =
      (dec P (cfg P).ic 0 (w0 i)).getD m d := by
  rw [dec_getD 0 _ m hm, dec_getD 0 _ m hm]
  unfold sig
  rw [trC_not]
  rintro ⟨_, h⟩
  have h' : (kindsAt P 0)[m] = CoinKind.E := h
  have h'' : CoinKind.A = CoinKind.E := hK.symm.trans h'
  cases h''

theorem al_sig (w1) (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (i : Fin P.n)
    (L : Label P.n P.t) (v : Fin P.n) :
    al cfg P (sig cfg P C Δ w1 w0 i) L v = al cfg P (w0 i) L v := by
  obtain ⟨hk, hK⟩ := kA_kind (P := P) L v
  have e : offIC P L + 2 * (dlt P + 1) + v.val = offIC P L + (2 * (dlt P + 1) + v.val) := by
    omega
  unfold al cf
  rw [e, sig_A w1 w0 i _ hk hK]

theorem SH_sig (w1 w1') (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (i : Fin P.n) (m : ℕ) :
    SH cfg P C Δ w1' i (sig cfg P C Δ w1 w0 i) m = SH cfg P C Δ w1' i (w0 i) m := by
  have h : ∀ L, HH cfg P C Δ (sig cfg P C Δ w1 w0 i) L = HH cfg P C Δ (w0 i) L := by
    intro L
    have : al cfg P (sig cfg P C Δ w1 w0 i) L = al cfg P (w0 i) L :=
      funext fun v => al_sig w1 w0 i L v
    unfold HH ZZ
    rw [this]
  unfold SH
  simp only [h]

theorem sig_injective (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    Function.Injective (sig cfg P C Δ w1) := by
  intro a b hab
  funext i k
  have hs : SH cfg P C Δ w1 i (a i) k.val = SH cfg P C Δ w1 i (b i) k.val := by
    rw [← SH_sig w1 w1 a i, ← SH_sig w1 w1 b i, hab]
  have h := congrFun (congrFun hab i) k
  unfold sig at h
  rw [hs] at h
  exact (trC cfg P k _).injective h

noncomputable def sigE (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) ≃ (Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) :=
  Equiv.ofBijective (sig cfg P C Δ w1) (Finite.injective_iff_bijective.1 (sig_injective w1))

theorem sig_ce (w1) (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (i : Fin P.n) (m : ℕ)
    (hm : m < (kindsAt P 0).length) (hK : (kindsAt P 0)[m] = CoinKind.E) :
    ce (dec P (cfg P).ic 0 (sig cfg P C Δ w1 w0 i)) m =
      ce (dec P (cfg P).ic 0 (w0 i)) m + SH cfg P C Δ w1 i (w0 i) m := by
  rw [ce_dec 0 _ m hm hK, ce_dec 0 _ m hm hK]
  have h : ∃ hk : (coord (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm).val < (kindsAt P 0).length,
      (kindsAt P 0)[(coord (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm).val] = CoinKind.E := ⟨hm, hK⟩
  have e : sig cfg P C Δ w1 w0 i (coord 0 m hm) =
      (eqE (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm hK).symm
        (eqE (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm hK (w0 i (coord 0 m hm)) +
          SH cfg P C Δ w1 i (w0 i) m) := by
    unfold sig
    have e' : ∀ v, trC cfg P (coord (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm) v =
        ((eqE (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm hK).trans (Equiv.addRight v)).trans
          (eqE (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm hK).symm := by
      intro v
      unfold trC
      exact dif_pos h
    rw [e']
    rfl
  rw [e]
  exact (eqE (𝔼 := 𝔼) (I := (cfg P).ic) 0 m hm hK).apply_symm_apply _

/-! ### The polynomial `p` -/

theorem pp_deg (hC : C.card ≤ P.t) : (pp (𝔼 := 𝔼) cfg P C).natDegree ≤ P.t := by
  unfold pp
  refine le_trans (natDegree_prod_le _ _) (le_trans ?_ hC)
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1) fun c _ => ?_) (by simp)
  refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans (natDegree_C_mul_le _ _) natDegree_X_le

theorem pk_zero : pk (𝔼 := 𝔼) cfg P C 0 = 1 := by
  unfold pk pp
  rw [coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_eq_one fun c _ => by simp

theorem pv_sum (hC : C.card ≤ P.t) (i : Fin P.n) :
    ∑ k : Fin (P.t + 1), pk (𝔼 := 𝔼) cfg P C k * ptE P (cfg P) i ^ (k : ℕ) = pv cfg P C i := by
  unfold pv pk
  rw [eval_eq_sum_range' (n := P.t + 1) (Nat.lt_succ_of_le (pp_deg hC))]
  rw [Finset.sum_range]

theorem pv_C (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (c : Fin P.n) (hc : c ∈ C) :
    pv (𝔼 := 𝔼) cfg P C c = 0 := by
  unfold pv pp
  rw [eval_prod]
  refine Finset.prod_eq_zero hc ?_
  have h0 : (cfg P).pt c ≠ 0 := hadm.2.1 c (fun h => hD (h ▸ hc))
  have h : (ptE P (cfg P) c : 𝔼) ≠ 0 := (_root_.map_ne_zero _).2 h0
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ h, sub_self]

theorem xi_holder (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (h : lholder P.dealer L ∈ C) : xi cfg P C Δ L = 0 := by
  funext r
  cases L with
  | W i l => simp [xi, pv_C hadm hD i h]
  | S i j => simp [xi, pv_C hadm hD i h]
  | Q i j => exact absurd h hD
  | R i j => simp [xi, pv_C hadm hD j h]

theorem xi_sender (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (L : Label P.n P.t)
    (h : lsender P.dealer L ∈ C) : xi cfg P C Δ L = 0 := by
  funext r
  cases L with
  | W i l => exact absurd h hD
  | S i j => exact absurd h hD
  | Q i j => simp [xi, pv_C hadm hD i h]
  | R i j => simp [xi, pv_C hadm hD i h]

/-! ### The polynomial `H` -/

theorem al_mem (hadm : CfgAdm cfg P) (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t)
    (v : Fin P.n) : al cfg P w L v ∈ (cfg P).ic.A := by
  obtain ⟨hk, hK⟩ := kA_kind (P := P) L v
  have e : offIC P L + 2 * (dlt P + 1) + v.val = offIC P L + (2 * (dlt P + 1) + v.val) := by
    omega
  have hne : (cfg P).ic.A.Nonempty := ⟨_, hadm.1.α0_mem⟩
  unfold al
  rw [e, cf_dec_A 0 _ _ hk hK hne]
  exact Subtype.prop _

theorem ZZ_ne (hadm : CfgAdm cfg P) (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t)
    (r : Fin (cfg P).ic.h) :
    (ZZ cfg P C w L).eval (algebraMap 𝔽 𝔼 ((cfg P).ic.β r)) ≠ 0 := by
  unfold ZZ
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro γ hγ
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hγ
  have h := (Finset.mem_filter.1 (al_mem hadm w L v)).2.2 r
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun e => h ((algebraMap 𝔽 𝔼).injective e).symm

theorem val_HH (hadm : CfgAdm cfg P) (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) :
    val (cfg P).ic (HH cfg P C Δ w L) = xi cfg P C Δ L := by
  funext r
  change (HH cfg P C Δ w L).eval (algebraMap 𝔽 𝔼 ((cfg P).ic.β r)) = _
  unfold HH
  rw [eval_mul, eval_interp _ hadm.1.β_inj]
  exact mul_div_cancel₀ _ (ZZ_ne hadm w L r)

theorem HH_deg (hh : 1 ≤ P.h) (hC : C.card ≤ P.t) (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0)
    (L : Label P.n P.t) : (HH cfg P C Δ w L).natDegree ≤ dlt P := by
  unfold HH
  refine le_trans natDegree_mul_le ?_
  have h1 : (ZZ cfg P C w L).natDegree ≤ P.t := by
    unfold ZZ
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    exact le_trans Finset.card_image_le hC
  have h2 := natDegree_interp_le (𝔼 := 𝔼) (cfg P).ic
    (fun r => xi cfg P C Δ L r / (ZZ cfg P C w L).eval (algebraMap 𝔽 𝔼 ((cfg P).ic.β r)))
  have h3 : (cfg P).ic.h = P.h := rfl
  change _ ≤ P.h + P.t - 1
  omega

theorem HH_vanish (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) (c : Fin P.n)
    (hc : c ∈ C) : (HH cfg P C Δ w L).eval (algebraMap 𝔽 𝔼 (al cfg P w L c)) = 0 := by
  unfold HH ZZ
  rw [eval_mul, eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_image_of_mem _ hc) (by simp), zero_mul]

theorem HH_zero (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t)
    (h : xi cfg P C Δ L = 0) : HH cfg P C Δ w L = 0 := by
  unfold HH interp
  rw [h]
  simp

/-! ### The shifts at the coin positions -/

theorem SH_bmat (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) (i : Fin P.n)
    (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (k l : Fin (P.t + 1)) (r : Fin P.h) :
    SH cfg P C Δ w1 i w (((min k l : ℕ) * (P.t + 1) + (max k l : ℕ)) * P.h + r) =
      Δ r * pk cfg P C k * pk cfg P C l := by
  unfold SH
  rw [if_pos (bmat_idx_lt k l r)]
  have hh : 0 < P.h := lt_of_le_of_lt (Nat.zero_le _) r.2
  generalize hq : (min k l : ℕ) * (P.t + 1) + (max k l : ℕ) = q
  have e1 : (q * P.h + r) % P.h = r := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt r.2]
  have e2 : (q * P.h + r) / P.h = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt r.2, Nat.zero_add]
  have hmax : (max k l : ℕ) < P.t + 1 := max_lt k.2 l.2
  have e3 : q / (P.t + 1) = min (k : ℕ) l := by
    rw [← hq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hmax,
      Nat.zero_add]
  have e4 : q % (P.t + 1) = max (k : ℕ) l := by
    rw [← hq, Nat.mul_add_mod', Nat.mod_eq_of_lt hmax]
  rw [e1, e2, e3, e4]
  have e5 : dlt0 P Δ r = Δ r := by
    unfold dlt0
    rw [dif_pos r.2]
  rw [e5]
  rcases le_total (k : ℕ) l with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem SH_pad (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) (i : Fin P.n)
    (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (j : Fin P.n) (r : Fin P.h) :
    SH cfg P C Δ w1 i w (offPad P + (j : ℕ) * P.h + r) =
      -(Δ r * pv cfg P C i * pv cfg P C j) := by
  unfold SH
  rw [if_neg (by omega), if_pos (pad_idx_lt j r)]
  have hh : 0 < P.h := lt_of_le_of_lt (Nat.zero_le _) r.2
  have e0 : offPad P + (j : ℕ) * P.h + r - offPad P = (j : ℕ) * P.h + r := by omega
  have e1 : ((j : ℕ) * P.h + r) % P.h = r := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt r.2]
  have e2 : ((j : ℕ) * P.h + r) / P.h = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt r.2, Nat.zero_add]
  rw [e0, e1, e2]
  unfold dlt0 pvN
  rw [dif_pos r.2, dif_pos j.2]

theorem SH_ic (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) (i : Fin P.n)
    (w : Cw (𝔼 := 𝔼) P (cfg P).ic 0) (L : Label P.n P.t) (s : ℕ) (hs : s < blk P) :
    SH cfg P C Δ w1 i w (offIC P L + s) =
      if s < dlt P + 1 then (HH cfg P C Δ w L).coeff s
      else (Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P w1 L))) *
          HH cfg P C Δ w L).coeff (s - (dlt P + 1)) := by
  have hge : offPad P + P.n * P.h ≤ offIC P L + s := by
    unfold offIC; omega
  unfold SH
  rw [if_neg (by omega), if_neg (by omega)]
  have e0 : offIC P L + s - (offPad P + P.n * P.h) = labelIdx L * blk P + s := by
    unfold offIC blk; omega
  have hb : 0 < blk P := lt_of_le_of_lt (Nat.zero_le _) hs
  have e1 : (labelIdx L * blk P + s) % blk P = s := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hs]
  have e2 : (labelIdx L * blk P + s) / blk P = labelIdx L := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs, Nat.zero_add]
  rw [e0, e1, e2]
  have e3 : (allLabels P.n P.t)[labelIdx L]? = some L := by
    rw [List.getElem?_eq_getElem (labelIdx_lt L)]
    exact congrArg some (List.getElem_idxOf _)
  rw [e3]

/-! ### The shifted view -/

section Shift

variable (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1)
  (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (s : Fin P.n) (v v' : WView 𝔽 𝔼)
  (h0 : v.coinsAt 0 = dec P (cfg P).ic 0 (w0 s))
  (h0' : v'.coinsAt 0 = dec P (cfg P).ic 0 (sig cfg P C Δ w1 w0 s))
include h0 h0'

theorem sh_pad (j : Fin P.n) (r : Fin P.h) :
    pad P v' j r = pad P v j r - Δ r * pv cfg P C s * pv cfg P C j := by
  unfold pad
  obtain ⟨hk, hK⟩ := kinds0_low (P := P) _ (pad_idx_lt j r)
  rw [h0, h0', sig_ce w1 w0 s _ hk hK, SH_pad, ← sub_eq_add_neg]

theorem sh_icAlpha : icAlpha P v' = icAlpha P v ∧
    ∀ L u, icAlpha P v L u = al cfg P (w0 s) L u := by
  have h : ∀ L u, icAlpha P v L u = al cfg P (w0 s) L u := by
    intro L u
    unfold icAlpha al
    rw [h0]
  refine ⟨?_, h⟩
  funext L u
  rw [h]
  change cf (v'.coinsAt 0) _ = _
  rw [h0']
  exact al_sig w1 w0 s L u

variable (x x' : Fin P.h → 𝔼) (hx : v.input = some (List.ofFn x))
  (hx' : v'.input = some (List.ofFn x')) (hΔ : ∀ r, x' r = x r + Δ r)
include hx hx' hΔ

theorem sh_bmat (k l : Fin (P.t + 1)) (r : Fin P.h) :
    bmat P v' k l r = bmat P v k l r + Δ r * pk cfg P C k * pk cfg P C l := by
  unfold bmat
  split_ifs with h
  · have e : ∀ (u : WView 𝔽 𝔼) (y : Fin P.h → 𝔼), u.input = some (List.ofFn y) →
        sVec P u r = y r := by
      intro u y hu
      unfold sVec
      rw [hu, Option.getD_some, getD_ofFn _ _ _ r.2]
    rw [e v x hx, e v' x' hx', hΔ, h.1, h.2, pk_zero, mul_one, mul_one]
  · obtain ⟨hk, hK⟩ := kinds0_low (P := P) _
      (lt_of_lt_of_le (bmat_idx_lt k l r) (Nat.le_add_right _ (P.n * P.h)))
    rw [h0, h0', sig_ce w1 w0 s _ hk hK, SH_bmat]

theorem sh_gamma (hC : C.card ≤ P.t) (i : Fin P.n) (l : Fin (P.t + 1)) (r : Fin P.h) :
    gamma P (cfg P) v' i l r = gamma P (cfg P) v i l r +
      Δ r * pv cfg P C i * pk cfg P C l := by
  unfold gamma
  simp only [sh_bmat w1 w0 s v v' h0 h0' x x' hx hx' hΔ, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← pv_sum hC i, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sh_bval (hC : C.card ≤ P.t) (i j : Fin P.n) (r : Fin P.h) :
    bval P (cfg P) v' i j r = bval P (cfg P) v i j r +
      Δ r * pv cfg P C i * pv cfg P C j := by
  unfold bval
  simp only [sh_bmat w1 w0 s v v' h0 h0' x x' hx hx' hΔ, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← pv_sum hC i, ← pv_sum hC j]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Shift

end Priv

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Perfect privacy: the adversary's observations under the translated coins. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

theorem ite_ext {α : Sort*} {p : Prop} [Decidable p] {a b c : α} (h : p → a = b) :
    (if p then a else c) = (if p then b else c) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp, h hp]
  · rw [if_neg hp, if_neg hp]

theorem ite_ext' {α : Sort*} {p q : Prop} [Decidable p] [Decidable q] {a b c : α}
    (hpq : p ↔ q) (h : q → a = b) : (if p then a else c) = (if q then b else c) := by
  by_cases hq : q
  · rw [if_pos (hpq.2 hq), if_pos hq, h hq]
  · rw [if_neg (mt hpq.1 hq), if_neg hq]

theorem ite_ext2 {α : Sort*} {p : Prop} [Decidable p] {a b c d : α} (h : p → a = b)
    (h' : ¬ p → c = d) : (if p then a else c) = (if p then b else d) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp, h hp]
  · rw [if_neg hp, if_neg hp, h' hp]

theorem flatMap_ext {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ a, f a = g a) :
    l.flatMap f = l.flatMap g := by
  rw [funext h]

/-! ### The broadcasts as functions of abstract views -/

theorem r0Priv_eq_of {P : Params} (c : WSSCfg 𝔽 P) (v v' : WView 𝔽 𝔼) (i j : Fin P.n)
    (h : ∀ L : Label P.n P.t, IsTable P.dealer L → lsender P.dealer L = i →
      senderKey (icAlpha P v' L j) (icF P c v' L) (icG P v' L) =
        senderKey (icAlpha P v L j) (icF P c v L) (icG P v L) ∧
      (lholder P.dealer L = j → icF P c v' L = icF P c v L ∧ icG P v' L = icG P v L)) :
    r0Priv P c v' i j = r0Priv P c v i j := by
  unfold r0Priv
  refine flatMap_ext fun L => ?_
  refine ite_ext fun hL => ?_
  obtain ⟨h1, h2⟩ := h L hL.1 hL.2
  rw [h1]
  congr 1
  refine ite_ext fun hj => ?_
  rw [(h2 hj).1, (h2 hj).2]

theorem r1Bc_eq_of {P : Params} (c : WSSCfg 𝔽 P) (v v' : WView 𝔽 𝔼) (i : Fin P.n)
    (h1 : v'.coinsAt 1 = v.coinsAt 1)
    (hcp : ∀ L : Label P.n P.t, IsTable P.dealer L → lholder P.dealer L = i →
      heldPair P v' L = heldPair P v L ∨
        ∃ F G F' G' : 𝔼[X], heldPair P v L = some (F, G) ∧ heldPair P v' L = some (F', G') ∧
          Polynomial.C (algebraMap 𝔽 𝔼 (cf (v.coinsAt 1) (labelIdx L))) * F' + G' =
            Polynomial.C (algebraMap 𝔽 𝔼 (cf (v.coinsAt 1) (labelIdx L))) * F + G)
    (hrow : i ≠ P.dealer → invFlag P c v' i = invFlag P c v i ∧
      ∀ j : Fin P.n, j ≠ P.dealer → j ≠ i →
        phiFlag P c v' i j = phiFlag P c v i j ∧
        rowEval (gRow P c v' i) (c.pt j) + pad P v' j =
          rowEval (gRow P c v i) (c.pt j) + pad P v j ∧
        Option.map (fun r => rowEval (gRow P c v' i) (c.pt j) + r) (inPad P c v' i j) =
          Option.map (fun r => rowEval (gRow P c v i) (c.pt j) + r) (inPad P c v i j))
    (hdl : i = P.dealer → ∀ a b : Fin P.n, a ≠ P.dealer → b ≠ P.dealer → a ≠ b →
      Option.map (fun r => bval P c v' a b + r) (xv P c v' (.Q a b)) =
          Option.map (fun r => bval P c v a b + r) (xv P c v (.Q a b)) ∧
        Option.map (fun r => bval P c v' a b + r) (xv P c v' (.Q b a)) =
          Option.map (fun r => bval P c v a b + r) (xv P c v (.Q b a))) :
    r1Bc P c v' i = r1Bc P c v i := by
  unfold r1Bc
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine flatMap_ext fun L => ?_
    refine ite_ext fun hL => ?_
    rcases hcp L hL.1 hL.2 with h | ⟨F, G, F', G', e, e', k⟩
    · rw [h, h1]
    · rw [e, e', h1]
      dsimp only
      rw [k]
  · refine ite_ext2 (fun hiD => ?_) (fun hiD => ?_)
    · obtain ⟨hinv, hj⟩ := hrow hiD
      rw [hinv]
      refine congrArg _ (flatMap_ext fun j => ?_)
      refine ite_ext fun h => ?_
      obtain ⟨hphi, ha, hb⟩ := hj j h.1 h.2
      rw [hphi, ha]
      refine congrArg _ ?_
      revert hb
      generalize inPad P c v' i j = o'
      generalize inPad P c v i j = o
      generalize rowEval (gRow P c v' i) (c.pt j) = g'
      generalize rowEval (gRow P c v i) (c.pt j) = g
      intro hb
      cases o' <;> cases o <;> simp only [Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq] at hb ⊢
      rw [hb]
    · have hiD' : i = P.dealer := not_not.1 hiD
      refine flatMap_ext fun a => ?_
      refine flatMap_ext fun b => ?_
      refine ite_ext fun h => ?_
      obtain ⟨k1, k2⟩ := hdl hiD' a b h.1 h.2.1 h.2.2
      refine congrArg₂ (· ++ ·) ?_ ?_
      · revert k1
        generalize xv P c v' (.Q a b) = o'
        generalize xv P c v (.Q a b) = o
        generalize bval P c v' a b = g'
        generalize bval P c v a b = g
        intro k1
        cases o' <;> cases o <;> simp only [Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at k1 ⊢
        rw [k1]
      · revert k2
        generalize xv P c v' (.Q b a) = o'
        generalize xv P c v (.Q b a) = o
        generalize bval P c v' a b = g'
        generalize bval P c v a b = g
        intro k2
        cases o' <;> cases o <;> simp only [Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at k2 ⊢
        rw [k2]

theorem r2Bc_eq_of {P : Params} (c : WSSCfg 𝔽 P) (v v' : WView 𝔽 𝔼) (i : Fin P.n)
    (hfin : ∀ L : Label P.n P.t, IsTable P.dealer L → lsender P.dealer L = i →
      chat P c v' L = chat P c v L ∧ (chat P c v L → icMsg P c v' L = icMsg P c v L))
    (hdl : i = P.dealer → Uplan P c v' = Uplan P c v ∧
      (∀ k ∈ Uplan P c v, (fun l => gamma P c v' k l) = fun l => gamma P c v k l) ∧
      ∀ a b : Fin P.n, a ≠ P.dealer → b ≠ P.dealer → a ≠ b → b ∈ Uplan P c v →
        candItem P c v' (.Q a b) = candItem P c v (.Q a b))
    (hrow : i ≠ P.dealer → ∀ j : Fin P.n, j ≠ P.dealer → j ≠ i →
      disp c.wss (transcript P v') i j = disp c.wss (transcript P v) i j ∧
      chat P c v' (.R i j) = chat P c v (.R i j) ∧
      (∀ k, k ≠ P.dealer → k ≠ i → chat P c v' (.Q i k) = chat P c v (.Q i k)) ∧
      ((disp c.wss (transcript P v) i j ∨ chat P c v (.R i j) ∨
          ∃ k, k ≠ P.dealer ∧ k ≠ i ∧ chat P c v (.Q i k)) →
        candItem P c v' (.S i j) = candItem P c v (.S i j))) :
    r2Bc P c v' i = r2Bc P c v i := by
  unfold r2Bc
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine flatMap_ext fun L => ?_
    refine ite_ext fun h => ?_
    obtain ⟨c1, c2⟩ := hfin L h.1 h.2
    rw [c1]
    split_ifs with hc
    · rw [c2 hc]
    · rfl
  · refine ite_ext2 (fun hiD => ?_) (fun hiD => ?_)
    · obtain ⟨hU, hg, hQ⟩ := hdl hiD
      rw [hU]
      refine congrArg₂ (· ++ ·) (congrArg _ ?_) ?_
      · refine flatMap_ext fun k => ?_
        refine ite_ext fun hk => ?_
        rw [hg k hk]
      · refine flatMap_ext fun a => ?_
        refine flatMap_ext fun b => ?_
        refine ite_ext fun h => ?_
        rw [hQ a b h.1 h.2.1 h.2.2.1 h.2.2.2.2]
    · refine flatMap_ext fun j => ?_
      refine ite_ext' (and_congr_right fun hjD => and_congr_right fun hji => ?_) (fun h => ?_)
      · obtain ⟨hd, hR, hQ, _⟩ := hrow hiD j hjD hji
        rw [hd, hR]
        refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun k =>
          and_congr_right fun hkD => and_congr_right fun hki => ?_))
        rw [hQ k hkD hki]
      · obtain ⟨_, _, _, hS⟩ := hrow hiD j h.1 h.2.1
        rw [hS h.2.2]

section Priv

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}

/-- The run with the other secret and the translated round-`0` coins. -/
noncomputable def shR (R : Run (𝔼 := 𝔼) cfg P) (x1 : Fin P.h → 𝔼) : Run (𝔼 := 𝔼) cfg P :=
  { R with
    x := x1
    w0 := sig cfg P C (fun r => x1 r - R.x r) R.w1 R.w0 }

variable (R : Run (𝔼 := 𝔼) cfg P) (x1 : Fin P.h → 𝔼)


theorem sh_coins0 (i : Fin P.n) :
    (E C (shR (C := C) R x1) i).coinsAt 0 =
      dec P (cfg P).ic 0 (sig cfg P C (fun r => x1 r - R.x r) R.w1 R.w0 i) := by
  rw [E_coins0]
  rfl

theorem sh_coins1 (i : Fin P.n) : (E C (shR (C := C) R x1) i).coinsAt 1 = (E C R i).coinsAt 1 := by
  rw [E_coins1, E_coins1]
  rfl

theorem E_inp_D (S : Run (𝔼 := 𝔼) cfg P) :
    (E C S P.dealer).input = some (List.ofFn S.x) := by
  rw [E_input]
  unfold inp
  rw [if_pos rfl]
  rfl

theorem sh_msg (hC : C.card ≤ P.t) (s : Fin P.n) (L : Label P.n P.t)
    (hL : IsTable P.dealer L) (hs : lsender P.dealer L = s) :
    icMsg P (cfg P) (E C (shR (C := C) R x1) s) L = icMsg P (cfg P) (E C R s) L + xi cfg P C (fun r => x1 r - R.x r) L := by
  have h0 := E_coins0 C R s
  have h0' := sh_coins0 (C := C) R x1 s
  have hΔ : ∀ r, x1 r = R.x r + (fun r => x1 r - R.x r) r := fun r => by ring
  have hx : s = P.dealer → (E C R s).input = some (List.ofFn R.x) ∧
      (E C (shR (C := C) R x1) s).input = some (List.ofFn x1) := by
    rintro rfl
    exact ⟨E_inp_D R, by rw [E_inp_D]; rfl⟩
  funext r
  rw [Pi.add_apply]
  cases L with
  | W i l =>
    obtain ⟨a, b⟩ := hx hs.symm
    exact sh_gamma R.w1 R.w0 s _ _ h0 h0' R.x x1 a b hΔ hC i l r
  | S i j =>
    obtain ⟨a, b⟩ := hx hs.symm
    exact sh_bval R.w1 R.w0 s _ _ h0 h0' R.x x1 a b hΔ hC i j r
  | Q i j =>
    have e : i = s := hs
    subst e
    change pad P (E C (shR (C := C) R x1) i) j r = pad P (E C R i) j r +
      -((x1 r - R.x r) * pv cfg P C i * pv cfg P C j)
    rw [sh_pad R.w1 R.w0 i _ _ h0 h0' j r, ← sub_eq_add_neg]
  | R i j =>
    have e : i = s := hs
    subst e
    change pad P (E C (shR (C := C) R x1) i) j r = pad P (E C R i) j r +
      -((x1 r - R.x r) * pv cfg P C i * pv cfg P C j)
    rw [sh_pad R.w1 R.w0 i _ _ h0 h0' j r, ← sub_eq_add_neg]

theorem sh_alpha (s : Fin P.n) :
    icAlpha P (E C (shR (C := C) R x1) s) = icAlpha P (E C R s) ∧
      ∀ L u, icAlpha P (E C R s) L u = al cfg P (R.w0 s) L u :=
  sh_icAlpha R.w1 R.w0 s _ _ (E_coins0 C R s) (sh_coins0 (C := C) R x1 s)

theorem sh_icF (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (s : Fin P.n)
    (L : Label P.n P.t) (hL : IsTable P.dealer L) (hs : lsender P.dealer L = s) :
    icF P (cfg P) (E C (shR (C := C) R x1) s) L = icF P (cfg P) (E C R s) L + HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L := by
  have hh : 1 ≤ P.h := hadm.1.h_pos
  have hdeg : (HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L).natDegree ≤ dlt P := HH_deg hh hC _ _
  have hc : (fun k : Fin (dlt P + 1) => ce ((E C (shR (C := C) R x1) s).coinsAt 0) (offIC P L + k)) =
      (fun k : Fin (dlt P + 1) => ce ((E C R s).coinsAt 0) (offIC P L + k)) +
        fun k : Fin (dlt P + 1) => (HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L).coeff k := by
    funext k
    have hk : (k : ℕ) < blk P := by have := k.2; unfold blk; omega
    obtain ⟨hk', hK⟩ := kinds0_ic L (k : ℕ) hk
    rw [if_pos (by have := k.2; omega)] at hK
    rw [Pi.add_apply, sh_coins0, E_coins0, sig_ce R.w1 R.w0 s _ hk' hK, SH_ic _ _ _ L _ hk,
      if_pos k.2]
  unfold icF
  dsimp only
  rw [hc, polyOf_add, polyOf_coeff _ _ hdeg, sh_msg (C := C) R x1 hC s L hL hs, val_add,
    val_HH hadm]
  rw [add_sub_add_right_eq_sub]
  ring

theorem sh_icG (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (s : Fin P.n)
    (L : Label P.n P.t) :
    icG P (E C (shR (C := C) R x1) s) L = icG P (E C R s) L +
      Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P R.w1 L))) * HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L := by
  have hh : 1 ≤ P.h := hadm.1.h_pos
  have hdeg : (Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P R.w1 L))) *
      HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L).natDegree ≤ dlt P :=
    le_trans (natDegree_C_mul_le _ _) (HH_deg hh hC _ _)
  have hc : (fun k : Fin (dlt P + 1) =>
        ce ((E C (shR (C := C) R x1) s).coinsAt 0) (offIC P L + (dlt P + 1) + k)) =
      (fun k : Fin (dlt P + 1) => ce ((E C R s).coinsAt 0) (offIC P L + (dlt P + 1) + k)) +
        fun k : Fin (dlt P + 1) =>
          (Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P R.w1 L))) *
            HH cfg P C (fun r => x1 r - R.x r) (R.w0 s) L).coeff k := by
    funext k
    have hk : dlt P + 1 + (k : ℕ) < blk P := by have := k.2; unfold blk; omega
    obtain ⟨hk', hK⟩ := kinds0_ic L (dlt P + 1 + (k : ℕ)) hk
    rw [if_pos (by have := k.2; omega)] at hK
    have e : offIC P L + (dlt P + 1) + (k : ℕ) = offIC P L + (dlt P + 1 + (k : ℕ)) := by omega
    rw [Pi.add_apply, sh_coins0, E_coins0, e, sig_ce R.w1 R.w0 s _ hk' hK,
      SH_ic _ _ _ L _ hk, if_neg (by omega), Nat.add_sub_cancel_left]
  unfold icG
  rw [hc, polyOf_add, polyOf_coeff _ _ hdeg]

/-- Corrupt senders' private messages are the same. -/
theorem sh_priv_bad (s k : Fin P.n) (hs : s ∈ C) :
    (E C (shR (C := C) R x1) k).privFrom 0 s = (E C R k).privFrom 0 s := by
  rw [E_priv0, E_priv0, T0_priv, T0_priv, if_pos hs, if_pos hs]
  rfl

theorem sh_held_bad (k : Fin P.n) (L : Label P.n P.t) (hs : lsender P.dealer L ∈ C) :
    heldPair P (E C (shR (C := C) R x1) k) L = heldPair P (E C R k) L := by
  unfold heldPair
  rw [sh_priv_bad (C := C) R x1 _ k hs]

theorem sh_held_good (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t)
    (L : Label P.n P.t) (hL : IsTable P.dealer L) (hs : lsender P.dealer L ∉ C) :
    heldPair P (E C (shR (C := C) R x1) (lholder P.dealer L)) L =
      some (icF P (cfg P) (E C R (lsender P.dealer L)) L +
          HH cfg P C (fun r => x1 r - R.x r) (R.w0 (lsender P.dealer L)) L,
        icG P (E C R (lsender P.dealer L)) L +
          Polynomial.C (-(algebraMap 𝔽 𝔼 (dm cfg P R.w1 L))) *
            HH cfg P C (fun r => x1 r - R.x r) (R.w0 (lsender P.dealer L)) L) := by
  rw [heldPair_honest (C := C) (R := (shR (C := C) R x1)) hv hadm L hL hs,
    sh_icF (C := C) R x1 hv hadm hC _ L hL rfl, sh_icG (C := C) R x1 hv hadm hC _ L]

theorem sh_held_zero (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t)
    (L : Label P.n P.t) (hL : IsTable P.dealer L) (k : Fin P.n) (hk : lholder P.dealer L = k)
    (h0 : xi cfg P C (fun r => x1 r - R.x r) L = 0) : heldPair P (E C (shR (C := C) R x1) k) L = heldPair P (E C R k) L := by
  by_cases hs : lsender P.dealer L ∈ C
  · exact sh_held_bad (C := C) R x1 k L hs
  · subst hk
    rw [sh_held_good (C := C) R x1 hv hadm hC L hL hs, HH_zero _ _ h0,
      heldPair_honest (C := C) (R := R) hv hadm L hL hs]
    simp

theorem sh_xv (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (L : Label P.n P.t) (hL : IsTable P.dealer L) (k : Fin P.n) (hk : lholder P.dealer L = k) :
    xv P (cfg P) (E C (shR (C := C) R x1) k) L = (xv P (cfg P) (E C R k) L).map (· + xi cfg P C (fun r => x1 r - R.x r) L) := by
  by_cases hs : lsender P.dealer L ∈ C
  · unfold xv
    rw [sh_held_bad (C := C) R x1 k L hs, xi_sender hadm hD L hs]
    cases heldPair P (E C R k) L <;> simp
  · subst hk
    rw [xv_honest (C := C) (R := (shR (C := C) R x1)) hv hadm L hL hs,
      xv_honest (C := C) (R := R) hv hadm L hL hs, sh_msg (C := C) R x1 hC _ L hL rfl]
    rfl

theorem shR_x : (shR (C := C) R x1).x = x1 := rfl
theorem shR_ch1 : (shR (C := C) R x1).ch1 = R.ch1 := rfl

theorem sv0_in (S : Run (𝔼 := 𝔼) cfg P) (i : Fin P.n) : (SV0 S i).input = (E C S i).input := by
  rw [E_input]; rfl
theorem sv0_c0 (S : Run (𝔼 := 𝔼) cfg P) (i : Fin P.n) :
    (SV0 S i).coinsAt 0 = (E C S i).coinsAt 0 := by
  rw [E_coins0]; rfl
theorem sv1_c1 (S : Run (𝔼 := 𝔼) cfg P) (i : Fin P.n) :
    (SV1 C S i).coinsAt 1 = (E C S i).coinsAt 1 := by
  rw [SV1_coins1, E_coins1]
theorem sv2_bc (S : Run (𝔼 := 𝔼) cfg P) (i : Fin P.n) :
    ∀ j, (SV2 C S i).bcFrom 1 j = (E C S i).bcFrom 1 j := fun _ => rfl

attribute [local irreducible] S3 sig shR HH interp

/-- Round-`0` messages to corrupt parties. -/
theorem sh_r0 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (i j : Fin P.n) (hj : j ∈ C) :
    r0Priv P (cfg P) (E C (shR (C := C) R x1) i) i j = r0Priv P (cfg P) (E C R i) i j := by
  refine r0Priv_eq_of (cfg P) (E C R i) (E C (shR (C := C) R x1) i) i j fun L hL hs => ?_
  have hF := sh_icF (C := C) R x1 hv hadm hC i L hL hs
  have hG := sh_icG (C := C) R x1 hv hadm hC i L
  obtain ⟨ha, hal⟩ := sh_alpha (C := C) R x1 i
  have hvan : (HH cfg P C (fun r => x1 r - R.x r) (R.w0 i) L).eval (algebraMap 𝔽 𝔼 (icAlpha P (E C R i) L j)) = 0 := by
    rw [hal]
    exact HH_vanish _ _ j hj
  refine ⟨?_, fun h => ?_⟩
  · unfold senderKey
    rw [ha, hF, hG]
    simp only [eval_add, eval_mul, eval_C, hvan, mul_zero, add_zero]
  · have h0 : HH cfg P C (fun r => x1 r - R.x r) (R.w0 i) L = 0 :=
      HH_zero _ _ (xi_holder hadm hD L hL (h ▸ hj))
    rw [hF, hG, h0, mul_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩

theorem gRow_E (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (i : Fin P.n)
    (hi : i ∉ C) (hiD : i ≠ P.dealer) :
    gRow P (cfg P) (E C R i) i =
      rowOfCoeffs fun l => gamma P (cfg P) (E C R P.dealer) i l := by
  have hW := E_xv_row (C := C) (R := R) hv hadm hD i hi hiD
  have hall : allW P (cfg P) (E C R i) i := fun l => by rw [hW l]; rfl
  unfold gRow
  rw [if_pos hall]
  congr 1
  funext l
  rw [hW l]; rfl

theorem rowE (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (i : Fin P.n)
    (hi : i ∉ C) (hiD : i ≠ P.dealer) (j : Fin P.n) :
    rowEval (gRow P (cfg P) (E C R i) i) ((cfg P).pt j) =
      bval P (cfg P) (E C R P.dealer) i j := by
  rw [gRow_E (C := C) R hv hadm hD i hi hiD, rowEval_gamma]

theorem invFlag_false (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (i : Fin P.n)
    (hi : i ∉ C) (hiD : i ≠ P.dealer) : invFlag P (cfg P) (E C R i) i = false := by
  have hW := E_xv_row (C := C) (R := R) hv hadm hD i hi hiD
  have hall : allW P (cfg P) (E C R i) i := fun l => by rw [hW l]; rfl
  unfold invFlag
  rw [decide_eq_false_iff_not]
  rintro (h | ⟨j, hjD, hjk, h⟩)
  · exact h hall
  · have hS : xv P (cfg P) (E C R i) (.S i j) = some (bval P (cfg P) (E C R P.dealer) i j) :=
      xv_honest hv hadm (.S i j) ⟨hiD, hjD, Ne.symm hjk⟩ hD
    rcases h with h | ⟨x, hx, hne⟩
    · rw [hS] at h; cases h
    · rw [hS] at hx
      cases hx
      rw [rowE (C := C) R hv hadm hD i hi hiD] at hne
      exact hne rfl

theorem sh_bval_D (hC : C.card ≤ P.t) (i j : Fin P.n) (r : Fin P.h) :
    bval P (cfg P) (E C (shR (C := C) R x1) P.dealer) i j r = bval P (cfg P) (E C R P.dealer) i j r +
      (x1 r - R.x r) * pv cfg P C i * pv cfg P C j :=
  sh_bval R.w1 R.w0 P.dealer _ _ (E_coins0 C R _) (sh_coins0 (C := C) R x1 _) R.x x1
    (E_inp_D R) (by rw [E_inp_D, shR_x]) (fun r => by ring) hC i j r

theorem sh_gamma_D (hC : C.card ≤ P.t) (i : Fin P.n) (l : Fin (P.t + 1)) (r : Fin P.h) :
    gamma P (cfg P) (E C (shR (C := C) R x1) P.dealer) i l r = gamma P (cfg P) (E C R P.dealer) i l r +
      (x1 r - R.x r) * pv cfg P C i * pk cfg P C l :=
  sh_gamma R.w1 R.w0 P.dealer _ _ (E_coins0 C R _) (sh_coins0 (C := C) R x1 _) R.x x1
    (E_inp_D R) (by rw [E_inp_D, shR_x]) (fun r => by ring) hC i l r

/-- Round-`1` broadcasts of honest parties. -/
theorem sh_r1 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (i : Fin P.n) (hi : i ∉ C) :
    r1Bc P (cfg P) (E C (shR (C := C) R x1) i) i = r1Bc P (cfg P) (E C R i) i := by
  refine r1Bc_eq_of (cfg P) (E C R i) (E C (shR (C := C) R x1) i) i (sh_coins1 (C := C) R x1 i)
    (fun L hL hh => ?_) (fun hiD => ?_) (fun hiD a b haD hbD hab => ?_)
  · by_cases hs : lsender P.dealer L ∈ C
    · exact Or.inl (sh_held_bad (C := C) R x1 i L hs)
    · refine Or.inr ?_
      subst hh
      refine ⟨_, _, _, _, heldPair_honest (C := C) (R := R) hv hadm L hL hs,
        sh_held_good (C := C) R x1 hv hadm hC L hL hs, ?_⟩
      have hd : cf ((E C R (lholder P.dealer L)).coinsAt 1) (labelIdx L) = dm cfg P R.w1 L := by
        rw [E_coins1]
        rfl
      rw [hd, map_neg]
      ring
  · refine ⟨?_, fun j hjD hji => ?_⟩
    · rw [invFlag_false (C := C) (shR (C := C) R x1) hv hadm hD i hi hiD,
        invFlag_false (C := C) R hv hadm hD i hi hiD]
    · have hx : inPad P (cfg P) (E C (shR (C := C) R x1) i) i j =
          (inPad P (cfg P) (E C R i) i j).map (· + xi cfg P C (fun r => x1 r - R.x r) (.R j i)) :=
        sh_xv (C := C) R x1 hv hadm hC hD (.R j i) ⟨hjD, hiD, hji⟩ i rfl
      refine ⟨?_, ?_, ?_⟩
      · unfold phiFlag
        rw [hx, Option.isNone_map]
      · rw [rowE (C := C) (shR (C := C) R x1) hv hadm hD i hi hiD, rowE (C := C) R hv hadm hD i hi hiD]
        funext r
        rw [Pi.add_apply, Pi.add_apply, sh_bval_D (C := C) R x1 hC,
          sh_pad R.w1 R.w0 i _ _ (E_coins0 C R i) (sh_coins0 (C := C) R x1 i) j r]
        ring
      · rw [rowE (C := C) (shR (C := C) R x1) hv hadm hD i hi hiD, rowE (C := C) R hv hadm hD i hi hiD, hx,
          Option.map_map]
        refine congrArg (fun f => Option.map f (inPad P (cfg P) (E C R i) i j)) (funext fun y => ?_)
        funext r
        simp only [Function.comp_apply, Pi.add_apply, xi]
        rw [sh_bval_D (C := C) R x1 hC]
        ring
  · subst hiD
    have key : ∀ u v : Fin P.n, u ≠ P.dealer → v ≠ P.dealer → u ≠ v →
        (a = u ∧ b = v) ∨ (a = v ∧ b = u) →
        Option.map (fun r => bval P (cfg P) (E C (shR (C := C) R x1) P.dealer) a b + r)
            (xv P (cfg P) (E C (shR (C := C) R x1) P.dealer) (.Q u v)) =
          Option.map (fun r => bval P (cfg P) (E C R P.dealer) a b + r)
            (xv P (cfg P) (E C R P.dealer) (.Q u v)) := by
      intro u v huD hvD huv hab'
      rw [sh_xv (C := C) R x1 hv hadm hC hD (.Q u v) ⟨huD, hvD, huv⟩ P.dealer rfl,
        Option.map_map]
      refine congrArg (fun f => Option.map f (xv P (cfg P) (E C R P.dealer) (.Q u v)))
        (funext fun y => ?_)
      funext r
      simp only [Function.comp_apply, Pi.add_apply, xi]
      rw [sh_bval_D (C := C) R x1 hC]
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    exact ⟨key a b haD hbD hab (Or.inl ⟨rfl, rfl⟩),
      key b a hbD haD (Ne.symm hab) (Or.inr ⟨rfl, rfl⟩)⟩

theorem sh_bc1 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (j : Fin P.n) : (T1 C (shR (C := C) R x1)).bcast j = (T1 C R).bcast j := by
  rw [T1_bc, T1_bc]
  by_cases hj : j ∈ C
  · rw [if_pos hj, if_pos hj, shR_ch1]
  · rw [if_neg hj, if_neg hj,
      r1Bc_congr (c := cfg P) (v := SV1 C (shR (C := C) R x1) j) (v' := E C (shR (C := C) R x1) j) (base1 C (shR (C := C) R x1) j) (sv1_c1 (shR (C := C) R x1) j),
      r1Bc_congr (c := cfg P) (v := SV1 C R j) (v' := E C R j) (base1 C R j) (sv1_c1 R j),
      sh_r1 (C := C) R x1 hv hadm hC hD j hj]

theorem sh_tr1 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (k : Fin P.n) : Tr1 P (E C (shR (C := C) R x1) k) (E C R k) := by
  have h : (T1 C (shR (C := C) R x1)).bcast = (T1 C R).bcast := funext (sh_bc1 (C := C) R x1 hv hadm hC hD)
  refine tr1_of_bc P fun j => ?_
  rw [E_eq, E_eq]
  change (List.ofFn (T1 C (shR (C := C) R x1)).bcast).getD j none = (List.ofFn (T1 C R).bcast).getD j none
  rw [h]

theorem sh_chat (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (L : Label P.n P.t) (hL : IsTable P.dealer L) (s : Fin P.n) (hs : lsender P.dealer L = s)
    (hsC : s ∉ C) :
    chat P (cfg P) (E C (shR (C := C) R x1) s) L = chat P (cfg P) (E C R s) L ∧
      (chat P (cfg P) (E C R s) L →
        icMsg P (cfg P) (E C (shR (C := C) R x1) s) L = icMsg P (cfg P) (E C R s) L) := by
  subst hs
  by_cases hh : lholder P.dealer L ∈ C
  · have h0 : xi cfg P C (fun r => x1 r - R.x r) L = 0 := xi_holder hadm hD L hL hh
    have h1 : icMsg P (cfg P) (E C (shR (C := C) R x1) (lsender P.dealer L)) L =
        icMsg P (cfg P) (E C R (lsender P.dealer L)) L := by
      rw [sh_msg (C := C) R x1 hC _ L hL rfl, h0, add_zero]
    refine ⟨?_, fun _ => h1⟩
    unfold chat
    rw [(sh_tr1 (C := C) R x1 hv hadm hC hD _).cp, h1,
      sh_icF (C := C) R x1 hv hadm hC _ L hL rfl, sh_icG (C := C) R x1 hv hadm hC,
      HH_zero _ _ h0, mul_zero, add_zero, add_zero]
  · have a := chat_false (C := C) (R := R) hv hadm L hL hsC hh
    have b := chat_false (C := C) (R := (shR (C := C) R x1)) hv hadm L hL hsC hh
    exact ⟨propext ⟨fun h => absurd h b, fun h => absurd h a⟩, fun h => absurd h a⟩

theorem sh_Uplan (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C) :
    Uplan P (cfg P) (E C (shR (C := C) R x1) P.dealer) = Uplan P (cfg P) (E C R P.dealer) := by
  unfold Uplan
  refine Finset.filter_congr fun k _ => ?_
  refine and_congr_right fun hk => ?_
  rw [eta_congr (c := cfg P) (sh_tr1 (C := C) R x1 hv hadm hC hD P.dealer)]
  refine or_congr Iff.rfl (or_congr (exists_congr fun j => and_congr_right fun hp => ?_)
    (exists_congr fun l => ?_))
  · rw [(sh_chat (C := C) R x1 hv hadm hC hD (.S k j) hp P.dealer rfl hD).1]
  · rw [(sh_chat (C := C) R x1 hv hadm hC hD (.W k l) hk P.dealer rfl hD).1]

theorem cand_of_held {v v' : WView 𝔽 𝔼} (c : WSSCfg 𝔽 P) (L : Label P.n P.t)
    (h : heldPair P v L = heldPair P v' L) : candItem P c v L = candItem P c v' L := by
  unfold candItem
  rw [h]

theorem disp_false (hv : P.Valid) (hadm : CfgAdm cfg P) (hD : P.dealer ∉ C) (i j : Fin P.n)
    (hi : i ∉ C) (hj : j ∉ C) (hiD : i ≠ P.dealer) (hjD : j ≠ P.dealer) (hij : i ≠ j) :
    ¬ disp (cfg P).wss (Gam C R) i j := by
  have pad_of : ∀ a b : Fin P.n, a ∉ C → b ∉ C → a ≠ P.dealer → b ≠ P.dealer → a ≠ b →
      inPad P (cfg P) (E C R b) b a = some (pad P (E C R a) b) := by
    intro a b ha _ haD hbD hab
    exact xv_honest (C := C) (R := R) hv hadm (.R a b) ⟨haD, hbD, hab⟩ ha
  have ea : ∀ a b : Fin P.n, a ∉ C → a ≠ P.dealer → b ≠ P.dealer → b ≠ a →
      (Gam C R).a a b = some (bval P (cfg P) (E C R P.dealer) a b + pad P (E C R a) b) := by
    intro a b ha haD hbD hba
    rw [Gam_a hv ha haD hbD hba, rowE (C := C) R hv hadm hD a ha haD]
  have ebn : ∀ a b : Fin P.n, a ∉ C → b ∉ C → a ≠ P.dealer → b ≠ P.dealer → a ≠ b →
      bn (cfg P).wss (Gam C R) b a =
        some (bval P (cfg P) (E C R P.dealer) a b + pad P (E C R a) b) := by
    intro a b ha hb haD hbD hab
    unfold bn
    have hphi : (Gam C R).phi b a = false := by
      rw [Gam_phi hv hb hbD haD hab]
      unfold phiFlag
      rw [pad_of a b ha hb haD hbD hab]
      rfl
    have hb' : (Gam C R).b b a =
        some (bval P (cfg P) (E C R P.dealer) a b + pad P (E C R a) b) := by
      rw [Gam_b hv hb hbD haD hab, pad_of a b ha hb haD hbD hab,
        rowE (C := C) R hv hadm hD b hb hbD, bval_symm (cfg P) _ b a]
      rfl
    change (if (Gam C R).phi b a = true then none else (Gam C R).b b a) = _
    rw [hphi]
    exact hb'
  have eaD : ∀ a b : Fin P.n, a ∉ C → a ≠ P.dealer → b ≠ P.dealer → a ≠ b →
      (Gam C R).aD a b = some (bval P (cfg P) (E C R P.dealer) a b + pad P (E C R a) b) := by
    intro a b ha haD hbD hab
    have hQ : xv P (cfg P) (E C R P.dealer) (.Q a b) = some (pad P (E C R a) b) :=
      xv_honest (C := C) (R := R) hv hadm (.Q a b) ⟨haD, hbD, hab⟩ ha
    rw [Gam_aD hv hD haD hbD hab, hQ]
    rfl
  have ebD : ∀ a b : Fin P.n, b ∉ C → a ≠ P.dealer → b ≠ P.dealer → a ≠ b →
      (Gam C R).bD a b = some (bval P (cfg P) (E C R P.dealer) a b + pad P (E C R b) a) := by
    intro a b hb haD hbD hab
    have hQ : xv P (cfg P) (E C R P.dealer) (.Q b a) = some (pad P (E C R b) a) :=
      xv_honest (C := C) (R := R) hv hadm (.Q b a) ⟨hbD, haD, Ne.symm hab⟩ hb
    rw [Gam_bD hv hD haD hbD hab, hQ]
    rfl
  have e1 := ea i j hi hiD hjD (Ne.symm hij)
  have e2 := ea j i hj hjD hiD hij
  have e3 := ebn i j hi hj hiD hjD hij
  have e4 := ebn j i hj hi hjD hiD (Ne.symm hij)
  have e5 := eaD i j hi hiD hjD hij
  have e6 := ebD i j hj hiD hjD hij
  have e4' : bn (cfg P).wss (Gam C R) i j =
      some (bval P (cfg P) (E C R P.dealer) i j + pad P (E C R j) i) := by
    rw [bval_symm (cfg P) _ i j]
    exact e4
  have e2' : (Gam C R).a j i =
      some (bval P (cfg P) (E C R P.dealer) i j + pad P (E C R j) i) := by
    rw [bval_symm (cfg P) _ i j]
    exact e2
  rintro (h | h | h | h)
  · exact h ⟨_, e1, e3⟩
  · exact h ⟨_, e2', e4'⟩
  · exact h ⟨_, e1, e5⟩
  · exact h ⟨_, e4', e6⟩

/-- Round-`2` broadcasts of honest parties. -/
theorem sh_r2 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (i : Fin P.n) (hi : i ∉ C) :
    r2Bc P (cfg P) (E C (shR (C := C) R x1) i) i = r2Bc P (cfg P) (E C R i) i := by
  refine r2Bc_eq_of (cfg P) (E C R i) (E C (shR (C := C) R x1) i) i
    (fun L hL hs => sh_chat (C := C) R x1 hv hadm hC hD L hL i hs hi)
    (fun hiD => ?_) (fun hiD j hjD hji => ?_)
  · subst hiD
    have hsub := Uplan_sub (C := C) (R := R) hv hadm hD
    refine ⟨sh_Uplan (C := C) R x1 hv hadm hC hD, fun k hk => ?_, fun a b haD hbD hab hb => ?_⟩
    · funext l r
      rw [sh_gamma_D (C := C) R x1 hC, pv_C hadm hD k (hsub hk)]
      ring
    · have h0 : xi cfg P C (fun r => x1 r - R.x r) (.Q a b) = 0 := by
        funext r
        simp [xi, pv_C hadm hD b (hsub hb)]
      exact cand_of_held (cfg P) (.Q a b)
        (sh_held_zero (C := C) R x1 hv hadm hC (.Q a b) ⟨haD, hbD, hab⟩ P.dealer rfl h0)
  · have hiD' : i ≠ P.dealer := hiD
    refine ⟨disp_congr (c := cfg P) (sh_tr1 (C := C) R x1 hv hadm hC hD i) i j,
      (sh_chat (C := C) R x1 hv hadm hC hD (.R i j) ⟨hiD', hjD, Ne.symm hji⟩ i rfl hi).1,
      fun k hkD hki =>
        (sh_chat (C := C) R x1 hv hadm hC hD (.Q i k) ⟨hiD', hkD, Ne.symm hki⟩ i rfl hi).1,
      fun hc => ?_⟩
    have hj : j ∈ C := by
      by_contra hj
      rcases hc with hc | hc | ⟨k, hkD, hki, hc⟩
      · have e : transcript P (E C R i) = Gam C R := transcript_E _
        rw [e] at hc
        exact disp_false (C := C) R hv hadm hD i j hi hj hiD' hjD (Ne.symm hji) hc
      · exact chat_false (C := C) (R := R) hv hadm (.R i j) ⟨hiD', hjD, Ne.symm hji⟩ hi hj hc
      · exact chat_false (C := C) (R := R) hv hadm (.Q i k) ⟨hiD', hkD, Ne.symm hki⟩ hi hD hc
    have h0 : xi cfg P C (fun r => x1 r - R.x r) (.S i j) = 0 := by
      funext r
      simp [xi, pv_C hadm hD j hj]
    exact cand_of_held (cfg P) (.S i j)
      (sh_held_zero (C := C) R x1 hv hadm hC (.S i j) ⟨hiD', hjD, Ne.symm hji⟩ i rfl h0)

/-! ### The observations -/

theorem sh_obs0 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C) :
    obsOf cfg P C 0 (S0 (shR (C := C) R x1)) (raw P ((shR (C := C) R x1)).w0) = obsOf cfg P C 0 (S0 R) (raw P R.w0) := by
  rw [obs0_eq, obs0_eq]
  refine Prod.ext (funext fun i => funext fun j => ?_) rfl
  change (if i ∉ C ∧ j ∈ C then some (r0Priv P (cfg P) (SV0 (shR (C := C) R x1) i) i j) else none) =
    (if i ∉ C ∧ j ∈ C then some (r0Priv P (cfg P) (SV0 R i) i j) else none)
  refine ite_ext (fun h => ?_)
  rw [r0Priv_congr (v := SV0 (shR (C := C) R x1) i) (v' := E C (shR (C := C) R x1) i) (cfg P) (sv0_in (shR (C := C) R x1) i) (sv0_c0 (shR (C := C) R x1) i),
    r0Priv_congr (v := SV0 R i) (v' := E C R i) (cfg P) (sv0_in R i) (sv0_c0 R i),
    sh_r0 (C := C) R x1 hv hadm hC hD i j h.2]

theorem sh_obs1 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C) :
    obsOf cfg P C 1 (S1 C (shR (C := C) R x1)) (raw P ((shR (C := C) R x1)).w1) = obsOf cfg P C 1 (S1 C R) (raw P R.w1) := by
  rw [obs1_eq, obs1_eq]
  refine Prod.ext rfl (funext fun i => ?_)
  change (if i ∉ C then some (r1Bc P (cfg P) (SV1 C (shR (C := C) R x1) i) i) else none) =
    (if i ∉ C then some (r1Bc P (cfg P) (SV1 C R i) i) else none)
  refine ite_ext (fun h => ?_)
  rw [r1Bc_congr (c := cfg P) (v := SV1 C (shR (C := C) R x1) i) (v' := E C (shR (C := C) R x1) i) (base1 C (shR (C := C) R x1) i) (sv1_c1 (shR (C := C) R x1) i),
    r1Bc_congr (c := cfg P) (v := SV1 C R i) (v' := E C R i) (base1 C R i) (sv1_c1 R i),
    sh_r1 (C := C) R x1 hv hadm hC hD i h]

theorem sh_obs2 (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C) :
    obsOf cfg P C 2 (S2 C (shR (C := C) R x1)) (noc P) = obsOf cfg P C 2 (S2 C R) (noc P) := by
  rw [obs2_eq, obs2_eq]
  refine Prod.ext rfl (funext fun i => ?_)
  change (if i ∉ C then some (r2Bc P (cfg P) (SV2 C (shR (C := C) R x1) i) i) else none) =
    (if i ∉ C then some (r2Bc P (cfg P) (SV2 C R i) i) else none)
  refine ite_ext (fun h => ?_)
  rw [r2Bc_congr (c := cfg P) (v := SV2 C (shR (C := C) R x1) i) (v' := E C (shR (C := C) R x1) i) (base2 C (shR (C := C) R x1) i) (sv2_bc (shR (C := C) R x1) i),
    r2Bc_congr (c := cfg P) (v := SV2 C R i) (v' := E C R i) (base2 C R i) (sv2_bc R i),
    sh_r2 (C := C) R x1 hv hadm hC hD i h]

end Priv

end RoundOptVSS.Supplement.DevW
end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Assembly of the security part of Theorem 7.1. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

section Final

variable {cfg : (P : Params) → WSSCfg 𝔽 P} {P : Params} {C : Finset (Fin P.n)}

/-! ### Perfect privacy -/

theorem tail_priv (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (x0 x1 : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) (s0 : A.σ)
    (w0 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 0) (w1 : Fin P.n → Cw (𝔼 := 𝔼) P (cfg P).ic 1) :
    (shareTail cfg P C x0 A s0 w0 w1).map Prod.snd =
      (shareTail cfg P C x1 A s0 (sig cfg P C (fun r => x1 r - x0 r) w1 w0) w1).map Prod.snd := by
  have h0 : obsOf cfg P C 0
        (S0 (mkR cfg P x1 (sig cfg P C (fun r => x1 r - x0 r) w1 w0) (ach P) w1 (ach P) (ach P)
          (ach P))) (raw P (sig cfg P C (fun r => x1 r - x0 r) w1 w0)) =
      obsOf cfg P C 0 (S0 (mkR cfg P x0 w0 (ach P) w1 (ach P) (ach P) (ach P))) (raw P w0) :=
    sh_obs0 (C := C) (mkR cfg P x0 w0 (ach P) w1 (ach P) (ach P) (ach P)) x1 hv hadm hC hD
  have h1 : ∀ c0 : AdvChoice P (WMsg 𝔽 𝔼), obsOf cfg P C 1
        (S1 C (mkR cfg P x1 (sig cfg P C (fun r => x1 r - x0 r) w1 w0) c0 w1 (ach P) (ach P)
          (ach P))) (raw P w1) =
      obsOf cfg P C 1 (S1 C (mkR cfg P x0 w0 c0 w1 (ach P) (ach P) (ach P))) (raw P w1) :=
    fun c0 => sh_obs1 (C := C) (mkR cfg P x0 w0 c0 w1 (ach P) (ach P) (ach P)) x1 hv hadm hC hD
  have h2 : ∀ c0 c1 : AdvChoice P (WMsg 𝔽 𝔼), obsOf cfg P C 2
        (S2 C (mkR cfg P x1 (sig cfg P C (fun r => x1 r - x0 r) w1 w0) c0 w1 c1 (ach P)
          (ach P))) (noc P) =
      obsOf cfg P C 2 (S2 C (mkR cfg P x0 w0 c0 w1 c1 (ach P) (ach P))) (noc P) :=
    fun c0 c1 => sh_obs2 (C := C) (mkR cfg P x0 w0 c0 w1 c1 (ach P) (ach P)) x1 hv hadm hC hD
  unfold shareTail
  dsimp only
  rw [h0]
  simp only [PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun p0 => ?_)
  rw [h1]
  refine congrArg _ (funext fun p1 => ?_)
  rw [h2]
  rfl

theorem priv (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hD : P.dealer ∉ C)
    (x0 x1 : Fin P.h → 𝔼) (A : ShareAdv P (WMsg 𝔽 𝔼) 𝔼) :
    (shareExec (Pr cfg) P C x0 A).map (fun o => o.adv) =
      (shareExec (Pr cfg) P C x1 A).map (fun o => o.adv) := by
  have key : ∀ x : Fin P.h → 𝔼, (shareExec (Pr cfg) P C x A).map (fun o => o.adv) =
      (A.init none).bind fun s0 => (U1 cfg P).bind fun w1 => (U0 cfg P).bind fun w0 =>
        (shareTail cfg P C x A s0 w0 w1).map Prod.snd := by
    intro x
    rw [shareExec_eq, if_neg hD, PMF.map_bind]
    refine congrArg _ (funext fun s0 => ?_)
    rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_comm (U0 cfg P) (U1 cfg P) _)
    refine congrArg _ (funext fun w0 => ?_)
    rw [PMF.map_bind]
    refine congrArg _ (funext fun w1 => ?_)
    rw [PMF.map_comp]
    rfl
  rw [key, key]
  refine congrArg _ (funext fun s0 => ?_)
  refine congrArg _ (funext fun w1 => ?_)
  conv_rhs =>
    rw [show U0 (𝔼 := 𝔼) cfg P =
        (U0 (𝔼 := 𝔼) cfg P).map (sigE (C := C) (Δ := fun r => x1 r - x0 r) w1) from
      (uniform_map_equiv _).symm]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun w0 => ?_)
  exact tail_priv (C := C) hv hadm hC hD x0 x1 A s0 w0 w1

/-! ### Outputs and the honest view -/

variable (R : Run (𝔼 := 𝔼) cfg P)

/-- The keys delivered in the reconstruction round. -/
noncomputable def KD (C : Finset (Fin P.n)) (R : Run (𝔼 := 𝔼) cfg P) :
    Fin P.n → Option (Fin (mWS P.n) → 𝔼) :=
  fun j => ((T3 C R).bcast j).bind (parseVK P.n)

theorem S4_eq (i : Fin P.n) : S4 C R i =
    { input := (E C R i).input
      coins := (E C R i).coins ++ [decodeCoins P (cfg P).ic 3 []]
      priv := (E C R i).priv ++ [List.ofFn fun j => (T3 C R).priv j i]
      bc := (E C R i).bc ++ [List.ofFn (T3 C R).bcast] } := rfl

theorem S4_base (i : Fin P.n) : Base (S4 C R i) (E C R i) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [S4_eq]
  · rw [S4_eq, E_eq]
    rfl
  · rw [S4_eq, E_eq]
    rfl

theorem S4_tr (i : Fin P.n) : transcript P (S4 C R i) = Gam C R := by
  have h1 : ∀ j, (S4 C R i).bcFrom 1 j = (E C R i).bcFrom 1 j := fun j => by
    rw [S4_eq, E_eq]
    rfl
  have h2 : ∀ j, (S4 C R i).bcFrom 2 j = (E C R i).bcFrom 2 j := fun j => by
    rw [S4_eq, E_eq]
    rfl
  rw [← transcript_E (C := C) (R := R) i]
  unfold transcript
  simp only [h1, h2]

theorem S4_bc3 (i j : Fin P.n) : (S4 C R i).bcFrom 3 j = (T3 C R).bcast j := by
  rw [S4_eq, E_eq]
  change (List.ofFn (T3 C R).bcast).getD j.val none = _
  rw [getD_ofFn _ _ _ j.2]

theorem Out_E (i : Fin P.n) (K : Fin P.n → Option (Fin (mWS P.n) → 𝔼))
    (τ : Fin P.n → Option (WMsg 𝔽 𝔼)) :
    wssOut P (cfg P) (E C R i) i K τ =
      Dec (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R i)) (toOpening P τ)
        (fun w => (K w).map (slotOf P.dealer)) := by
  unfold wssOut
  rw [transcript_E]

theorem out_eq (s : Unit) (i : Fin P.n) : (outcomeOf C R s).out i =
    wssOut P (cfg P) (E C R i) i (KD C R)
      (fun j => ((T3 C R).bcast j).bind parseOpening) := by
  change wssOut P (cfg P) (S4 C R i) i (fun j => ((S4 C R i).bcFrom 3 j).bind (parseVK P.n))
    (fun j => ((S4 C R i).bcFrom 3 j).bind parseOpening) = _
  unfold wssOut KD
  rw [S4_tr, transcript_E, storedKey_congr (P := P) (c := cfg P) (S4_base (C := C) R i)]
  simp only [S4_bc3]

theorem out_eq' {σ : Type} (s : σ) (i : Fin P.n) : (outcomeOf C R s).out i =
    Dec (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R i)) (tauOf C R)
      (fun w => (KD C R w).map (slotOf P.dealer)) := by
  have h : (outcomeOf C R s).out i = (outcomeOf C R ()).out i := rfl
  rw [h, out_eq, Out_E]
  rfl

theorem HC_of (K : Fin P.n → Option (Fin (mWS P.n) → 𝔼))
    (hK : ∀ j, j ∉ C → K j = some (vkVec P (cfg P) (E C R j))) :
    HC C R (fun w => (K w).map (slotOf P.dealer)) := by
  intro w hw
  refine ⟨slotOf P.dealer (vkVec P (cfg P) (E C R w)), ?_, fun L hL => ?_⟩
  · change (K w).map (slotOf P.dealer) = _
    rw [hK w hw]
    rfl
  · exact slot_vkVec P (cfg P) (E C R w) L hL

theorem KD_honest (hv : P.Valid) (j : Fin P.n) (hj : j ∉ C) :
    KD C R j = some (vkVec P (cfg P) (E C R j)) := by
  unfold KD
  rw [bc3_honest C R hv hj, Option.bind_some, parseVK_recon]

/-- An honest party's view read from the honest joint view. -/
noncomputable def viewOf (cfg : (P : Params) → WSSCfg 𝔽 P) {P : Params} {C : Finset (Fin P.n)}
    (S : HonestView P C (WMsg 𝔽 𝔼) 𝔼) (j : {i : Fin P.n // i ∉ C}) : WView 𝔽 𝔼 :=
  ⟨(S j).1.map List.ofFn,
    [decodeCoins P (cfg P).ic 0 ((S j).2.1 0), decodeCoins P (cfg P).ic 1 ((S j).2.1 1),
      decodeCoins P (cfg P).ic 2 ((S j).2.1 2)],
    [List.ofFn ((S j).2.2.1 0), List.ofFn ((S j).2.2.1 1), List.ofFn ((S j).2.2.1 2)],
    [List.ofFn ((S j).2.2.2 0), List.ofFn ((S j).2.2.2 1), List.ofFn ((S j).2.2.2 2)]⟩

theorem viewOf_eq {σ : Type} (s : σ) (j : {i : Fin P.n // i ∉ C}) :
    viewOf cfg (Outcome.view (C := C) (outcomeOf C R s)) j = E C R j.1 := by
  rw [E_eq]
  rfl

/-- The committed value for a corrupt dealer. -/
noncomputable def rhoC (cfg : (P : Params) → WSSCfg 𝔽 P) {P : Params} {C : Finset (Fin P.n)}
    (H0 : Finset (Fin P.n)) (S : HonestView P C (WMsg 𝔽 𝔼) 𝔼) : Fin P.h → 𝔼 :=
  ∑ j ∈ H0, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss H0 j) •
    rowEval (if h : j ∉ C then
      (if inU (cfg P).wss (transcript P (viewOf cfg S ⟨j, h⟩)) j then
          ((transcript P (viewOf cfg S ⟨j, h⟩)).u j).getD 0
        else gRow P (cfg P) (viewOf cfg S ⟨j, h⟩) j)
      else 0) (0 : 𝔽)

theorem rhoC_eq {σ : Type} (s : σ) (H0 : Finset (Fin P.n)) (hH0 : ∀ j ∈ H0, j ∉ C) :
    rhoC cfg H0 (Outcome.view (C := C) (outcomeOf C R s)) =
      ∑ j ∈ H0, algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss H0 j) •
        rowEval (prow C R j) (0 : 𝔽) := by
  unfold rhoC
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dif_pos (hH0 j hj), viewOf_eq, transcript_E]
  rfl

/-! ### The event on a good run -/

/-- On a good run all honest parties output `Out ∈ {ρ, ⊥}`, with `ρ = x` for an honest dealer. -/
theorem good_out (hv : P.Valid) (hadm : CfgAdm cfg P) (hC : C.card ≤ P.t) (hG : Good C R)
    (H0 : Finset (Fin P.n)) (hH0 : ∀ j ∈ H0, j ∉ C) (hH0c : H0.card = P.t + 1)
    (x ρ : Fin P.h → 𝔼) (hx : R.x = x) (hρh : P.dealer ∉ C → ρ = x)
    (hρc : P.dealer ∈ C → ρ = ∑ j ∈ H0,
      algebraMap 𝔽 𝔼 (lagrangeAtZero (cfg P).wss H0 j) • rowEval (prow C R j) (0 : 𝔽))
    (K : Fin P.n → Option (Fin (mWS P.n) → 𝔼))
    (hK : ∀ j, j ∉ C → K j = some (vkVec P (cfg P) (E C R j))) :
    ∃ v : Option (Fin P.h → 𝔼), (v = none ∨ v = some ρ) ∧
      (∀ i, i ∉ C → Dec (cfg P).wss (Gam C R) (storedKey P (cfg P) (E C R i)) (tauOf C R)
        (fun w => (K w).map (slotOf P.dealer)) = v) ∧ (P.dealer ∉ C → v = some x) := by
  have hk := HC_of (C := C) R K hK
  by_cases hD : P.dealer ∈ C
  · by_cases hrej : Reject (cfg P).wss (Gam C R) (fun w => (K w).map (slotOf P.dealer))
    · refine ⟨none, Or.inl rfl, fun i _ => ?_, fun h => absurd hD h⟩
      unfold Dec
      exact if_pos hrej
    · refine ⟨some ρ, Or.inr rfl, fun i hi => ?_, fun h => absurd hD h⟩
      unfold Dec
      refine (if_neg hrej).trans (congrArg some ?_)
      rw [hρc hD]
      exact corrupt_dealer (C := C) (R := R) hv hadm hC hG hD H0 hH0 hH0c i hi _ hk hrej
  · refine ⟨some x, Or.inr (by rw [hρh hD]), fun i hi => ?_, fun _ => rfl⟩
    rw [← hx]
    exact honest_dealer (C := C) (R := R) hv hadm hC hG hD i hi _ hk

theorem Dec_none_iff {W : WSSParams 𝔽} (Γ : WSSTranscript 𝔽 𝔼 W.n W.t W.h)
    (key : Label W.n W.t → ICKey 𝔼) (τ : WSSOpening 𝔼 W.n W.t W.h) (k : Assignment 𝔼 W.n) :
    Dec W Γ key τ k = none ↔ Reject W Γ k := by
  unfold Dec
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨(by intro h'; cases h'), fun h' => absurd h' h⟩

end Final

end RoundOptVSS.Supplement.DevW

namespace RoundOptVSS.Supplement

open RoundOptVSS.Supplement.DevW

theorem chk_theorem_7_1_security :
    ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
      (cfg : (P : Params) → WSSCfg 𝔽 P),
      IsBTDOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) ∧
      (∀ P : Params, (wssScheme (𝔼 := 𝔼) cfg).ℓ P = mWS P.n) ∧
      IsKeyUniformWSSOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) (epsWSS cfg) := by
  intro 𝔽 𝔼 _ _ _ _ _ cfg
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro P hv hadm C hC x A B o ho
    change o ∈ (exec (Pr cfg) P C x A B).support at ho
    rw [exec_Dist, PMF.mem_support_map_iff] at ho
    obtain ⟨q, _, rfl⟩ := ho
    refine ⟨fun j hj => ⟨?_, ?_, ?_⟩, fun i _ => ?_⟩
    · exact KD_honest (C := C) q.1 hv j hj
    · exact tau_honest (C := C) (R := q.1) hv hj
    · exact vkVec_congr (c := cfg P) (v := E C q.1 j) (v' := S1 C q.1 j) ⟨rfl, rfl, fun _ => rfl⟩
    · exact out_eq' (C := C) q.1 q.2 i |>.trans (Out_E (C := C) q.1 i _ _).symm
  · intro P hv hadm C hC
    refine ⟨fun x A => ?_, fun hD x0 x1 A => priv (C := C) hv hadm hC hD x0 x1 A⟩
    obtain ⟨H0, hsub, hH0c⟩ := Finset.exists_subset_card_eq (honest_card (C := C) hv hC)
    have hH0 : ∀ j ∈ H0, j ∉ C := fun j hj => (Finset.mem_filter.1 (hsub hj)).2
    refine ⟨fun S => if P.dealer ∉ C then x else rhoC cfg H0 S, fun B => ?_⟩
    set ρ : HonestView P C (WMsg 𝔽 𝔼) 𝔼 → (Fin P.h → 𝔼) :=
      fun S => if P.dealer ∉ C then x else rhoC cfg H0 S with hρ
    have bound : ∀ s : Set (Outcome P (WMsg 𝔽 𝔼) (WView 𝔽 𝔼) 𝔼 A.σ),
        (∀ q : Run (𝔼 := 𝔼) cfg P × A.σ, q.1.x = x → Good C q.1 → outcomeOf C q.1 q.2 ∈ s) →
        1 - epsWSS cfg P ≤ (exec (Pr cfg) P C x A B).toOuterMeasure s := by
      intro s hs
      rw [exec_Dist, PMF.toOuterMeasure_map_apply]
      refine one_sub_le_of_compl _ _ {q | ¬ Good C q.1} _
        (good_prob (cfg := cfg) (C := C) x A B hv hadm) fun q hq hbad => ?_
      exact hs q (Dist_support cfg P C x A B q hq) (not_not.1 hbad)
    have main : ∀ (q : Run (𝔼 := 𝔼) cfg P × A.σ), q.1.x = x → Good C q.1 →
        ∀ K : Fin P.n → Option (Fin (mWS P.n) → 𝔼),
          (∀ j, j ∉ C → K j = some (vkVec P (cfg P) (E C q.1 j))) →
          ∃ v : Option (Fin P.h → 𝔼),
            (v = none ∨ v = some (ρ (Outcome.view (C := C) (outcomeOf C q.1 q.2)))) ∧
            (∀ i, i ∉ C → Dec (cfg P).wss (Gam C q.1) (storedKey P (cfg P) (E C q.1 i))
              (tauOf C q.1) (fun w => (K w).map (slotOf P.dealer)) = v) ∧
            (P.dealer ∉ C → v = some x) := by
      intro q hx hG K hK
      refine good_out (C := C) q.1 hv hadm hC hG H0 hH0 hH0c x _ hx (fun hD => ?_)
        (fun hD => ?_) K hK
      · simp only [hρ, if_pos hD]
      · simp only [hρ, if_neg (not_not.2 hD)]
        exact rhoC_eq (C := C) q.1 q.2 H0 hH0
    refine ⟨fun hD => ?_, ?_, ?_⟩
    · refine bound _ fun q hx hG => ?_
      obtain ⟨v, _, h2, h3⟩ := main q hx hG (KD C q.1) (KD_honest (C := C) q.1 hv)
      refine ⟨?_, fun i hi => ?_⟩
      · simp only [hρ, if_pos hD]
      · exact (out_eq' (C := C) q.1 q.2 i).trans ((h2 i hi).trans (h3 hD))
    · refine bound _ fun q hx hG => ?_
      obtain ⟨v, h1, h2, _⟩ := main q hx hG (KD C q.1) (KD_honest (C := C) q.1 hv)
      exact ⟨v, h1, fun i hi => (out_eq' (C := C) q.1 q.2 i).trans (h2 i hi)⟩
    · refine bound _ fun q hx hG => ?_
      intro K hK
      have hK' : ∀ j, j ∉ C → K j = some (vkVec P (cfg P) (E C q.1 j)) := hK
      obtain ⟨v, h1, h2, h3⟩ := main q hx hG K hK'
      refine ⟨⟨v, h1, fun i hi => ?_, h3⟩, fun i _ τ1 τ2 _ _ => ?_⟩
      · exact (Out_E (C := C) q.1 i _ _).trans (h2 i hi)
      · change wssOut P (cfg P) (E C q.1 i) i K τ1 = none ↔
          wssOut P (cfg P) (E C q.1 i) i K τ2 = none
        rw [Out_E (C := C) q.1 i K τ1, Out_E (C := C) q.1 i K τ2, Dec_none_iff, Dec_none_iff]

end RoundOptVSS.Supplement

end

section
open scoped Polynomial ENNReal
open Polynomial Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! The `Communication` clause of Theorem 7.1. -/

namespace RoundOptVSS.Supplement.DevW

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]

/-! ### Sizes of values -/

theorem cm_int (z : ℤ) : valSize (MVal.int z : MVal 𝔼) = 2 := rfl

theorem cm_fld (x : 𝔼) : valSize (MVal.fld x) = 2 := rfl

theorem cm_cons (a b : MVal 𝔼) : valSize (MVal.cons a b) = 1 + valSize a + valSize b := by
  simp only [valSize, MVal.ints, MVal.flds, List.length_cons, List.length_append]
  omega

theorem cm_ofList_nil : valSize (MVal.ofList [] : MVal 𝔼) = 1 := rfl

theorem cm_ofList_cons (a : MVal 𝔼) (l : List (MVal 𝔼)) :
    valSize (MVal.ofList (a :: l)) = 1 + valSize a + valSize (MVal.ofList l) :=
  cm_cons _ _

theorem cm_layList {α : Type} (f : α → MVal 𝔼) (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, valSize (f a) ≤ B) →
      valSize (layList f l) ≤ 1 + l.length * (B + 1)
  | [], _ => by simp [layList, cm_ofList_nil]
  | a :: l, h => by
      have h1 := h a (by simp)
      have h2 := cm_layList f B l (fun x hx => h x (by simp [hx]))
      have e : valSize (layList f (a :: l)) = 1 + valSize (f a) + valSize (layList f l) :=
        cm_ofList_cons _ _
      rw [e, List.length_cons, Nat.add_mul]
      omega

theorem cm_layList_le {α : Type} (f : α → MVal 𝔼) (B n : ℕ) (l : List α)
    (h : ∀ a ∈ l, valSize (f a) ≤ B) (hn : l.length ≤ n) :
    valSize (layList f l) ≤ 1 + n * (B + 1) :=
  (cm_layList f B l h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

theorem cm_layNat (k : ℕ) : valSize (layNat k : MVal 𝔼) = 2 := rfl

theorem cm_layBool (b : Bool) : valSize (layBool b : MVal 𝔼) = 2 := rfl

theorem cm_layCode (L : LCode) : valSize (layCode L : MVal 𝔼) = 10 := rfl

theorem cm_layFl (l : List 𝔼) (n : ℕ) (hn : l.length ≤ n) : valSize (layFl l) ≤ 1 + n * 3 :=
  cm_layList_le _ 2 n l (fun _ _ => le_of_eq (cm_fld _)) hn

/-! ### Items -/

/-- All lists in an item have the lengths of an honest item. -/
def ItemOK (n h : ℕ) : Item 𝔽 𝔼 → Prop
  | .pair _ F G => F.length ≤ n + h + 2 ∧ G.length ≤ n + h + 2
  | .key _ _ => True
  | .cp _ _ T => T.length ≤ n + h + 2
  | .inv _ => True
  | .phi _ _ => True
  | .a _ x => x.length ≤ n + h + 2
  | .b _ x => x.length ≤ n + h + 2
  | .aD _ _ x => x.length ≤ n + h + 2
  | .bD _ _ x => x.length ≤ n + h + 2
  | .fin _ r => ∀ x, r = some x → x.length ≤ n + h + 2
  | .U s => s.length ≤ n + h + 2
  | .u _ rows => rows.length ≤ n + h + 2 ∧ ∀ r ∈ rows, r.length ≤ n + h + 2
  | .cand _ x Q => x.length ≤ n + h + 2 ∧ Q.length ≤ n + h + 2
  | .badCand _ => True
  | .vk k => k.length ≤ 6 * (n + h + 2) ^ 2
  | .fallback x => x.length ≤ n + h + 2

theorem cm_item (n h : ℕ) (it : Item 𝔽 𝔼) (hit : ItemOK n h it) :
    valSize (layItem it) ≤ 60 * (n + h + 2) ^ 2 := by
  have hM : 2 ≤ n + h + 2 := by omega
  unfold ItemOK at hit
  generalize hMdef : n + h + 2 = M at *
  have hM2 : M * 2 ≤ M ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hM
  have h4 : 4 ≤ M ^ 2 := by omega
  cases it with
  | pair L F G =>
      have a := cm_layFl F M hit.1
      have b := cm_layFl G M hit.2
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode]
      omega
  | key L k =>
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode, cm_fld]
      omega
  | cp L d T =>
      have a := cm_layFl T M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode, cm_fld]
      omega
  | inv b =>
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layBool]
      omega
  | phi j b =>
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layBool]
      omega
  | a j x =>
      have a := cm_layFl x M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | b j x =>
      have a := cm_layFl x M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | aD i j x =>
      have a := cm_layFl x M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | bD i j x =>
      have a := cm_layFl x M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | fin L r =>
      have a : valSize (layOpt layFl r : MVal 𝔼) ≤ 4 + M * 3 := by
        cases r with
        | none => simp only [layOpt, cm_int]; omega
        | some x =>
            have a := cm_layFl x M (hit x rfl)
            simp only [layOpt, cm_cons, cm_int]
            omega
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode]
      omega
  | U s =>
      have a : valSize (layList layNat s : MVal 𝔼) ≤ 1 + M * 3 :=
        cm_layList_le _ 2 M s (fun _ _ => le_of_eq (cm_layNat _)) hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | u i rows =>
      have a : valSize (layList layFl rows : MVal 𝔼) ≤ 1 + M * (1 + M * 3 + 1) :=
        cm_layList_le _ (1 + M * 3) M rows (fun r hr => cm_layFl r M (hit.2 r hr)) hit.1
      have e : M * (1 + M * 3 + 1) = M * 2 + 3 * M ^ 2 := by ring
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | cand L x Q =>
      have a := cm_layFl x M hit.1
      have b := cm_layFl Q M hit.2
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode]
      omega
  | badCand L =>
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat, cm_layCode]
      omega
  | vk k =>
      have a := cm_layFl k (6 * M ^ 2) hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega
  | fallback x =>
      have a := cm_layFl x M hit
      simp only [layItem, cm_ofList_cons, cm_ofList_nil, cm_layNat]
      omega

/-! ### Honest messages -/

/-- A message with at most `k` items, all of honest shape. -/
def MsgOK (n h k : ℕ) (m : WMsg 𝔽 𝔼) : Prop := m.length ≤ k ∧ ∀ it ∈ m, ItemOK n h it

theorem msgOK_nil (n h k : ℕ) : MsgOK n h k ([] : WMsg 𝔽 𝔼) := ⟨by simp, by simp⟩

theorem msgOK_one {n h : ℕ} {it : Item 𝔽 𝔼} (hit : ItemOK n h it) : MsgOK n h 1 [it] :=
  ⟨le_rfl, by simpa using hit⟩

theorem msgOK_cons {n h k : ℕ} {it : Item 𝔽 𝔼} {m : WMsg 𝔽 𝔼} (hit : ItemOK n h it)
    (hm : MsgOK n h k m) : MsgOK n h (k + 1) (it :: m) :=
  ⟨by simpa using hm.1, by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [hit, hm.2 x hx]⟩

theorem msgOK_append {n h a b : ℕ} {x y : WMsg 𝔽 𝔼} (hx : MsgOK n h a x) (hy : MsgOK n h b y) :
    MsgOK n h (a + b) (x ++ y) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add hx.1 hy.1, by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    exacts [hx.2 z hz, hy.2 z hz]⟩

theorem msgOK_mono {n h a b : ℕ} {x : WMsg 𝔽 𝔼} (hx : MsgOK n h a x) (hab : a ≤ b) :
    MsgOK n h b x := ⟨hx.1.trans hab, hx.2⟩

theorem msgOK_flatMap {α : Type} {n h k : ℕ} (f : α → WMsg 𝔽 𝔼) :
    ∀ l : List α, (∀ a ∈ l, MsgOK n h k (f a)) → MsgOK n h (l.length * k) (l.flatMap f)
  | [], _ => by simpa using msgOK_nil (𝔽 := 𝔽) (𝔼 := 𝔼) n h 0
  | a :: l, H => by
      rw [List.flatMap_cons]
      exact msgOK_mono (msgOK_append (H a (by simp))
        (msgOK_flatMap f l fun x hx => H x (by simp [hx])))
        (by rw [List.length_cons, Nat.add_mul]; omega)

theorem msgOK_ite {n h k : ℕ} {p : Prop} [Decidable p] {x y : WMsg 𝔽 𝔼}
    (hx : MsgOK n h k x) (hy : MsgOK n h k y) : MsgOK n h k (if p then x else y) := by
  split_ifs
  exacts [hx, hy]

theorem allLabels_length (n t : ℕ) :
    (allLabels n t).length = n * (t + 1) + n * (n * 3) := by
  simp [allLabels, List.length_flatMap]

section Send

variable (P : Params) (c : WSSCfg 𝔽 P) (v : WView 𝔽 𝔼)

theorem labels_le (hv : P.Valid) : (allLabels P.n P.t).length ≤ 4 * (P.n + P.h + 2) ^ 2 := by
  have ht : P.t + 1 ≤ P.n := by unfold Params.Valid at hv; omega
  have hn : P.n ≤ P.n + P.h + 2 := by omega
  rw [allLabels_length]
  have h1 : P.n * (P.t + 1) ≤ (P.n + P.h + 2) * (P.n + P.h + 2) :=
    Nat.mul_le_mul hn (ht.trans hn)
  have h2 : P.n * (P.n * 3) ≤ (P.n + P.h + 2) * ((P.n + P.h + 2) * 3) :=
    Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)
  nlinarith

theorem coeffList_len (hv : P.Valid) (F : 𝔼[X]) :
    (coeffList (dlt P) F).length ≤ P.n + P.h + 2 := by
  unfold Params.Valid at hv
  simp only [coeffList, List.length_ofFn, dlt]
  omega

theorem candItem_ok (hv : P.Valid) (L : Label P.n P.t) : ItemOK P.n P.h (candItem P c v L) := by
  unfold candItem
  split
  · exact ⟨by rw [List.length_ofFn]; show P.h ≤ _; omega, coeffList_len P hv _⟩
  · trivial

theorem h_le : P.h ≤ P.n + P.h + 2 := by omega

theorem ofFn_h (f : Fin P.h → 𝔼) : (List.ofFn f).length ≤ P.n + P.h + 2 := by
  rw [List.length_ofFn]; omega

theorem r0_ok (hv : P.Valid) (i j : Fin P.n) :
    MsgOK P.n P.h ((allLabels P.n P.t).length * 2) (r0Priv P c v i j) := by
  unfold r0Priv
  refine msgOK_flatMap _ _ fun L _ => msgOK_ite ?_ (msgOK_nil _ _ _)
  refine msgOK_append (a := 1) (b := 1) (msgOK_ite (msgOK_one ?_) (msgOK_nil _ _ _))
    (msgOK_one ?_)
  · exact ⟨coeffList_len P hv _, coeffList_len P hv _⟩
  · trivial

theorem r1_ok (hv : P.Valid) (i : Fin P.n) :
    MsgOK P.n P.h ((allLabels P.n P.t).length * 1 + (P.n * (P.n * 2) + P.n * 3 + 1))
      (r1Bc P c v i) := by
  unfold r1Bc
  refine msgOK_append (msgOK_flatMap _ _ fun L _ => msgOK_ite ?_ (msgOK_nil _ _ _)) ?_
  · split
    · exact msgOK_one (coeffList_len P hv _)
    · exact msgOK_one (Nat.zero_le _)
  split_ifs
  · refine msgOK_mono (msgOK_cons (k := P.n * 3) ?_ ?_) (by omega)
    · trivial
    have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 3)
      (fun j : Fin P.n => if j ≠ P.dealer ∧ j ≠ i then
        [Item.phi j (phiFlag P c v i j),
          Item.a j (List.ofFn (rowEval (gRow P c v i) (c.pt j) + pad P v j))] ++
        (match inPad P c v i j with
         | some r => [Item.b j (List.ofFn (rowEval (gRow P c v i) (c.pt j) + r))]
         | none => [])
      else []) (List.finRange P.n) (fun j _ => by
        refine msgOK_ite ?_ (msgOK_nil _ _ _)
        refine msgOK_append (a := 2) (b := 1) (msgOK_cons ?_ (msgOK_one (ofFn_h P _))) ?_
        · trivial
        split
        · exact msgOK_one (ofFn_h P _)
        · exact msgOK_nil _ _ _)
    rwa [List.length_finRange] at this
  · have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := P.n * 2)
      (fun i' : Fin P.n => (List.finRange P.n).flatMap fun j' =>
        if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' then
          (match xv P c v (.Q i' j') with
           | some r => [Item.aD i' j' (List.ofFn (bval P c v i' j' + r))]
           | none => []) ++
          (match xv P c v (.Q j' i') with
           | some r => [Item.bD i' j' (List.ofFn (bval P c v i' j' + r))]
           | none => [])
        else []) (List.finRange P.n) (fun i' _ => by
        have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 2)
          (fun j' : Fin P.n => if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' then
            (match xv P c v (.Q i' j') with
             | some r => [Item.aD i' j' (List.ofFn (bval P c v i' j' + r))]
             | none => []) ++
            (match xv P c v (.Q j' i') with
             | some r => [Item.bD i' j' (List.ofFn (bval P c v i' j' + r))]
             | none => [])
          else []) (List.finRange P.n) (fun j' _ => by
            refine msgOK_ite ?_ (msgOK_nil _ _ _)
            refine msgOK_append (a := 1) (b := 1) ?_ ?_
            · split
              · exact msgOK_one (ofFn_h P _)
              · exact msgOK_nil _ _ _
            · split
              · exact msgOK_one (ofFn_h P _)
              · exact msgOK_nil _ _ _)
        rwa [List.length_finRange] at this)
    rw [List.length_finRange] at this
    exact msgOK_mono this (by omega)

theorem r2_ok (hv : P.Valid) (i : Fin P.n) :
    MsgOK P.n P.h ((allLabels P.n P.t).length * 1 + (P.n * P.n + P.n * 1 + 1 + P.n))
      (r2Bc P c v i) := by
  unfold r2Bc
  refine msgOK_append (msgOK_flatMap _ _ fun L _ => msgOK_ite ?_ (msgOK_nil _ _ _)) ?_
  · refine msgOK_one ?_
    intro x hx
    split_ifs at hx
    cases hx
    exact ofFn_h P _
  split_ifs
  · refine msgOK_mono (msgOK_append (a := P.n * 1 + 1) (b := P.n * P.n)
      (msgOK_cons ?_ ?_) ?_) (by omega)
    · have hU : ∀ l : List (Fin P.n), (l >>= fun a => pure (a : ℕ)).length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simpa using ih
      show (List.map _ _).length ≤ _
      rw [List.length_map, hU]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_finRange]; omega
    · have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 1)
        (fun k : Fin P.n => if k ∈ Uplan P c v then
          [Item.u k (List.ofFn fun r : Fin P.h =>
            coeffList P.t ((rowOfCoeffs (fun l => gamma P c v k l) : Fin P.h → 𝔼[X]) r))]
          else []) (List.finRange P.n) (fun k _ => by
            refine msgOK_ite (msgOK_one ⟨?_, ?_⟩) (msgOK_nil _ _ _)
            · rw [List.length_ofFn]; exact h_le P
            · intro r hr
              rw [List.mem_ofFn] at hr
              obtain ⟨s, rfl⟩ := hr
              unfold Params.Valid at hv
              simp only [coeffList, List.length_ofFn]
              omega)
      rwa [List.length_finRange] at this
    · have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := P.n)
        (fun i' : Fin P.n => (List.finRange P.n).flatMap fun j' =>
          if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' ∧ i' ∉ Uplan P c v ∧ j' ∈ Uplan P c v then
            [candItem P c v (.Q i' j')] else []) (List.finRange P.n) (fun i' _ => by
          have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 1)
            (fun j' : Fin P.n => if i' ≠ P.dealer ∧ j' ≠ P.dealer ∧ i' ≠ j' ∧
                i' ∉ Uplan P c v ∧ j' ∈ Uplan P c v then
              [candItem P c v (.Q i' j')] else []) (List.finRange P.n) (fun j' _ =>
                msgOK_ite (msgOK_one (candItem_ok P c v hv _)) (msgOK_nil _ _ _))
          rw [List.length_finRange, Nat.mul_one] at this
          exact this)
      rwa [List.length_finRange] at this
  · have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 1)
      (fun j : Fin P.n => if j ≠ P.dealer ∧ j ≠ i ∧
          (disp c.wss (transcript P v) i j ∨ chat P c v (.R i j) ∨
            ∃ k, k ≠ P.dealer ∧ k ≠ i ∧ chat P c v (.Q i k)) then
        [candItem P c v (.S i j)] else []) (List.finRange P.n) (fun j _ =>
          msgOK_ite (msgOK_one (candItem_ok P c v hv _)) (msgOK_nil _ _ _))
    rw [List.length_finRange] at this
    exact msgOK_mono this (by omega)

theorem opening_ok (hv : P.Valid) (i : Fin P.n) :
    MsgOK P.n P.h (P.t + 1 + P.n * 1 + 1) (openingOf P c v i) := by
  unfold openingOf
  split_ifs
  · refine msgOK_mono (msgOK_append (a := P.t + 1) (b := P.n * 1) ?_ ?_) (by omega)
    · refine ⟨by simp, ?_⟩
      intro it hit
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hit
      exact candItem_ok P c v hv _
    · have := msgOK_flatMap (𝔽 := 𝔽) (𝔼 := 𝔼) (n := P.n) (h := P.h) (k := 1)
        (fun j : Fin P.n => if j ≠ P.dealer ∧ j ≠ i ∧ (transcript P v).rep (.R j i) = none ∧
            phiFlag P c v i j = false then
          [candItem P c v (.R j i)] else []) (List.finRange P.n) (fun j _ =>
            msgOK_ite (msgOK_one (candItem_ok P c v hv _)) (msgOK_nil _ _ _))
      rwa [List.length_finRange] at this
  · exact msgOK_mono (msgOK_one (n := P.n) (h := P.h)
      (it := (Item.fallback (List.ofFn (sVec P v)) : Item 𝔽 𝔼)) (ofFn_h P _)) (by omega)

theorem send_ok (hv : P.Valid) (i : Fin P.n) (r : Fin 4) :
    (∀ j, MsgOK P.n P.h (10 * (P.n + P.h + 2) ^ 2) ((sendFrom P c v i r).1 j)) ∧
      MsgOK P.n P.h (10 * (P.n + P.h + 2) ^ 2) (sendFrom P c v i r).2 := by
  have hl := labels_le P hv
  have ht : P.t + 1 ≤ P.n := by unfold Params.Valid at hv; omega
  have hn : P.n ≤ P.n + P.h + 2 := by omega
  have hM : 2 ≤ P.n + P.h + 2 := by omega
  have hn2 : P.n * P.n ≤ (P.n + P.h + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hn hn
  have hM2 : (P.n + P.h + 2) * 2 ≤ (P.n + P.h + 2) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_left _ hM
  have e : P.n * (P.n * 2) = 2 * (P.n * P.n) := by ring
  unfold sendFrom
  split_ifs
  · exact ⟨fun j => msgOK_mono (r0_ok P c v hv i j) (by omega), msgOK_nil _ _ _⟩
  · exact ⟨fun _ => msgOK_nil _ _ _, msgOK_mono (r1_ok P c v hv i) (by omega)⟩
  · exact ⟨fun _ => msgOK_nil _ _ _, msgOK_mono (r2_ok P c v hv i) (by omega)⟩
  · refine ⟨fun _ => msgOK_nil _ _ _, ?_⟩
    refine msgOK_mono (msgOK_cons ?_ (opening_ok P c v hv i)) (by omega)
    show (List.ofFn (vkVec P c v)).length ≤ _
    rw [List.length_ofFn]
    unfold mWS
    rw [pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

end Send

theorem cm_msg (n h : ℕ) (m : WMsg 𝔽 𝔼) (hm : MsgOK n h (10 * (n + h + 2) ^ 2) m) :
    valSize (layWMsg m) ≤ 1000 * (n + h + 2) ^ 4 := by
  have h1 : valSize (layWMsg m) ≤ 1 + (10 * (n + h + 2) ^ 2) * (60 * (n + h + 2) ^ 2 + 1) :=
    cm_layList_le _ _ _ m (fun it hit => cm_item n h it (hm.2 it hit)) hm.1
  have hM : 1 ≤ (n + h + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : (n + h + 2) ^ 4 = (n + h + 2) ^ 2 * (n + h + 2) ^ 2 := by ring
  rw [e]
  refine h1.trans ?_
  generalize (n + h + 2) ^ 2 = A at *
  have hA : A ≤ A * A := Nat.le_mul_self A
  nlinarith

/-! ### States -/

/-- The shape of a view after `k` rounds. -/
structure ViewOK (P : Params) (k : ℕ) (v : WView 𝔽 𝔼) : Prop where
  input : ∀ l, v.input = some l → l.length ≤ P.h
  coinsLen : v.coins.length ≤ k
  coins : ∀ l ∈ v.coins, l.length ≤ 20 * (P.n + P.h + 2) ^ 3
  privLen : v.priv.length ≤ k
  priv : ∀ l ∈ v.priv, l.length ≤ P.n ∧
    ∀ m ∈ l, ∀ x, m = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4
  bcLen : v.bc.length ≤ k
  bc : ∀ l ∈ v.bc, l.length ≤ P.n ∧
    ∀ m ∈ l, ∀ x, m = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4

theorem kinds_le (P : Params) (hv : P.Valid) (r : Fin 4) :
    (kindsAt P r).length ≤ 20 * (P.n + P.h + 2) ^ 3 := by
  have hl := labels_le P hv
  have ht : P.t + 1 ≤ P.n := by unfold Params.Valid at hv; omega
  have hn : P.n ≤ P.n + P.h + 2 := by omega
  have hh : P.h ≤ P.n + P.h + 2 := by omega
  have hM : 1 ≤ P.n + P.h + 2 := by omega
  have h23 : (P.n + P.h + 2) ^ 2 ≤ (P.n + P.h + 2) ^ 3 := Nat.pow_le_pow_right hM (by omega)
  unfold kindsAt
  split_ifs
  · have h1 : (P.t + 1) * (P.t + 1) * P.h ≤ (P.n + P.h + 2) ^ 3 := by
      rw [show (P.n + P.h + 2) ^ 3 =
        (P.n + P.h + 2) * (P.n + P.h + 2) * (P.n + P.h + 2) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (ht.trans hn) (ht.trans hn)) hh
    have h2 : P.n * P.h ≤ (P.n + P.h + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hn hh
    have h3 : 2 * (P.h + P.t - 1 + 1) + P.n ≤ 3 * (P.n + P.h + 2) := by omega
    have h4 : (allLabels P.n P.t).length * (2 * (P.h + P.t - 1 + 1) + P.n) ≤
        12 * (P.n + P.h + 2) ^ 3 := by
      refine (Nat.mul_le_mul hl h3).trans (le_of_eq ?_)
      ring
    simp only [List.length_append, List.length_replicate, List.length_flatMap,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  · rw [List.length_replicate]; omega
  · exact Nat.zero_le _

theorem viewOK_init (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (i : Fin P.n)
    (x : Option (Fin P.h → 𝔼)) : ViewOK P 0 ((wssProtocol cfg).init P i x) := by
  refine ⟨?_, le_rfl, by simp [wssProtocol], le_rfl, by simp [wssProtocol], le_rfl,
    by simp [wssProtocol]⟩
  intro l hl
  change x.map List.ofFn = some l at hl
  obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 hl
  simp

theorem mem_snoc {α : Type} {Q : α → Prop} {l : List α} {a : α} (h : ∀ x ∈ l, Q x) (ha : Q a) :
    ∀ x ∈ l ++ [a], Q x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact ha

theorem viewOK_recv (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (hv : P.Valid) (k : ℕ)
    (i : Fin P.n) (r : Fin 4) (st : WView 𝔽 𝔼) (hst : ViewOK P k st) (cs : List ℕ)
    (pr bc : Fin P.n → Option (WMsg 𝔽 𝔼))
    (hpr : ∀ j x, pr j = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4)
    (hbc : ∀ j x, bc j = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4) :
    ViewOK P (k + 1) ((wssProtocol cfg).recv P i r st cs pr bc) := by
  have box : ∀ f : Fin P.n → Option (WMsg 𝔽 𝔼),
      (∀ j x, f j = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4) →
      (List.ofFn f).length ≤ P.n ∧
        ∀ m ∈ List.ofFn f, ∀ x, m = some x →
          valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4 := by
    intro f hf
    refine ⟨by rw [List.length_ofFn], fun m hm x hx => ?_⟩
    rw [List.mem_ofFn] at hm
    obtain ⟨j, rfl⟩ := hm
    exact hf j x hx
  refine ⟨hst.input, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [wssProtocol] using hst.coinsLen
  · refine mem_snoc hst.coins ?_
    refine le_trans ?_ (kinds_le P hv r)
    unfold decodeCoins
    rw [List.length_zipWith]
    exact Nat.min_le_left _ _
  · simpa [wssProtocol] using hst.privLen
  · exact mem_snoc hst.priv (box pr hpr)
  · simpa [wssProtocol] using hst.bcLen
  · exact mem_snoc hst.bc (box bc hbc)

theorem cm_view (P : Params) (k : ℕ) (hk : k ≤ 4) (v : WView 𝔽 𝔼) (hv : ViewOK P k v) :
    valSize (layView v) ≤ 20000 * (P.n + P.h + 2) ^ 5 := by
  have hM : 2 ≤ P.n + P.h + 2 := by omega
  have hn : P.n ≤ P.n + P.h + 2 := by omega
  have hin : valSize (layOpt layFl v.input : MVal 𝔼) ≤ 4 + (P.n + P.h + 2) * 3 := by
    rcases hi : v.input with _ | l
    · simp only [layOpt, cm_int]; omega
    · have a := cm_layFl l (P.n + P.h + 2) ((hv.input l hi).trans (by omega))
      simp only [layOpt, cm_cons, cm_int]
      omega
  have hco : valSize (layList (layList layCoin) v.coins : MVal 𝔼) ≤
      1 + 4 * (1 + (20 * (P.n + P.h + 2) ^ 3) * 3 + 1) := by
    refine cm_layList_le _ _ 4 v.coins (fun l hl => ?_) (hv.coinsLen.trans hk)
    refine cm_layList_le _ 2 _ l (fun a _ => ?_) (hv.coins l hl)
    cases a <;> exact le_of_eq (cm_fld _)
  have box : ∀ bx : List (List (Option (WMsg 𝔽 𝔼))), bx.length ≤ k →
      (∀ l ∈ bx, l.length ≤ P.n ∧
        ∀ m ∈ l, ∀ x, m = some x → valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4) →
      valSize (layList (layList (layOpt layWMsg)) bx : MVal 𝔼) ≤
        1 + 4 * (1 + (P.n + P.h + 2) * (4 + 1000 * (P.n + P.h + 2) ^ 4 + 1) + 1) := by
    intro bx hlen hb
    refine cm_layList_le _ _ 4 bx (fun l hl => ?_) (hlen.trans hk)
    refine cm_layList_le _ _ _ l (fun m hm => ?_) ((hb l hl).1.trans hn)
    rcases hm' : m with _ | x
    · simp only [layOpt, cm_int]; omega
    · have a := (hb l hl).2 m hm x hm'
      simp only [layOpt, cm_cons, cm_int]
      omega
  have h1 := box v.priv hv.privLen hv.priv
  have h2 := box v.bc hv.bcLen hv.bc
  simp only [layView, cm_ofList_cons, cm_ofList_nil]
  generalize hMdef : P.n + P.h + 2 = M at *
  have p1 : M ≤ M ^ 5 := Nat.le_self_pow (by omega) M
  have p3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : M * (4 + 1000 * M ^ 4 + 1) = M * 5 + 1000 * M ^ 5 := by ring
  rw [e] at h1 h2
  omega

/-! ### Executions -/

theorem capped_size (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (m : Option (WMsg 𝔽 𝔼))
    (x : WMsg 𝔽 𝔼) (h : capped (wssProtocol cfg) P m = some x) :
    valSize (layWMsg x) ≤ 1000 * (P.n + P.h + 2) ^ 4 := by
  unfold capped at h
  rw [Option.filter_eq_some_iff] at h
  exact of_decide_eq_true h.2

theorem round_facts (cfg : (P : Params) → WSSCfg 𝔽 P) (P : Params) (hv : P.Valid)
    (C : Finset (Fin P.n)) (r : Fin 4) (st : Fin P.n → WView 𝔽 𝔼) {τ : Type}
    (adv : AdvObs P (WMsg 𝔽 𝔼) → PMF (AdvChoice P (WMsg 𝔽 𝔼) × τ))
    (p : RoundRec P (WMsg 𝔽 𝔼) × τ)
    (hp : p ∈ (runRound (wssProtocol cfg) P C r st adv).support) (k : ℕ)
    (hst : ∀ i, ViewOK P k (st i)) :
    (∀ i, ViewOK P (k + 1) (nextStates (wssProtocol cfg) P r st p.1 i)) ∧
      ∀ i, (∀ j, valSize (layWMsg (p.1.sent i j)) ≤ 1000 * (P.n + P.h + 2) ^ 4) ∧
        valSize (layWMsg (p.1.sentB i)) ≤ 1000 * (P.n + P.h + 2) ^ 4 := by
  unfold runRound at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨c, _, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨cs, _, rfl⟩ := hp
  refine ⟨fun i => ?_, fun i => ⟨fun j => ?_, ?_⟩⟩
  · exact viewOK_recv cfg P hv k i r _ (hst i) _ _ _
      (fun j x h => capped_size cfg P _ x h) (fun j x h => capped_size cfg P _ x h)
  · exact cm_msg _ _ _ ((send_ok P (cfg P) _ hv i r).1 j)
  · exact cm_msg _ _ _ (send_ok P (cfg P) _ hv i r).2

theorem communication (cfg : (P : Params) → WSSCfg 𝔽 P) :
    Communication (CfgAdm cfg) (wssLayout (𝔼 := 𝔼) cfg) (wssScheme (𝔼 := 𝔼) cfg).prot
      (fun P => P.n + P.h) (Polynomial.C 20000 * (Polynomial.X + Polynomial.C 2) ^ 5) := by
  intro P hv _
  have hev : (Polynomial.C 20000 * (Polynomial.X + Polynomial.C 2) ^ 5 :
      Polynomial ℕ).eval (P.n + P.h) = 20000 * (P.n + P.h + 2) ^ 5 := by
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]
  have hcap : 1000 * (P.n + P.h + 2) ^ 4 ≤ 20000 * (P.n + P.h + 2) ^ 5 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [hev]
  refine ⟨hcap, fun C _ x A B o ho i _ => ?_⟩
  change o ∈ (exec (wssProtocol cfg) P C x A B).support at ho
  unfold exec at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨s, hs, ho⟩ := ho
  rw [PMF.mem_support_map_iff] at ho
  obtain ⟨p3, hp3, rfl⟩ := ho
  unfold shareExec at hs
  dsimp only at hs
  rw [PMF.mem_support_bind_iff] at hs
  obtain ⟨s0, _, hs⟩ := hs
  rw [PMF.mem_support_bind_iff] at hs
  obtain ⟨p0, hp0, hs⟩ := hs
  rw [PMF.mem_support_bind_iff] at hs
  obtain ⟨p1, hp1, hs⟩ := hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨p2, hp2, rfl⟩ := hs
  have I0 := fun j : Fin P.n => viewOK_init (𝔼 := 𝔼) cfg P j
    (if j = P.dealer then some x else none)
  have F0 := round_facts cfg P hv C 0 _ _ p0 hp0 0 I0
  have F1 := round_facts cfg P hv C 1 _ _ p1 hp1 1 F0.1
  have F2 := round_facts cfg P hv C 2 _ _ p2 hp2 2 F1.1
  have F3 := round_facts cfg P hv C 3 _ _ p3 hp3 3 F2.1
  refine ⟨fun r => ?_, fun r => ?_⟩
  · match r with
    | 0 => exact cm_view P 0 (by omega) _ (I0 i)
    | 1 => exact cm_view P 1 (by omega) _ (F0.1 i)
    | 2 => exact cm_view P 2 (by omega) _ (F1.1 i)
    | 3 => exact cm_view P 3 (by omega) _ (F2.1 i)
    | 4 => exact cm_view P 4 le_rfl _ (F3.1 i)
  · match r with
    | 0 => exact ⟨fun j => ((F0.2 i).1 j).trans hcap, (F0.2 i).2.trans hcap⟩
    | 1 => exact ⟨fun j => ((F1.2 i).1 j).trans hcap, (F1.2 i).2.trans hcap⟩
    | 2 => exact ⟨fun j => ((F2.2 i).1 j).trans hcap, (F2.2 i).2.trans hcap⟩
    | 3 => exact ⟨fun j => ((F3.2 i).1 j).trans hcap, (F3.2 i).2.trans hcap⟩

theorem chk_theorem_7_1_security_communication :
    ∃ p : Polynomial ℕ,
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (cfg : (P : Params) → WSSCfg 𝔽 P),
        IsBTDOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) ∧
        (∀ P : Params, (wssScheme (𝔼 := 𝔼) cfg).ℓ P = mWS P.n) ∧
        IsKeyUniformWSSOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) (epsWSS cfg) ∧
        Communication (CfgAdm cfg) (wssLayout (𝔼 := 𝔼) cfg) (wssScheme (𝔼 := 𝔼) cfg).prot
          (fun P => P.n + P.h) p := by
  refine ⟨Polynomial.C 20000 * (Polynomial.X + Polynomial.C 2) ^ 5, ?_⟩
  intro 𝔽 𝔼 _ _ _ _ _ cfg
  obtain ⟨h1, h2, h3⟩ := chk_theorem_7_1_security 𝔽 𝔼 cfg
  exact ⟨h1, h2, h3, communication cfg⟩

end RoundOptVSS.Supplement.DevW
end

theorem solution : type_of% @RoundOptVSS.Supplement.DevW.chk_theorem_7_1_security_communication := @RoundOptVSS.Supplement.DevW.chk_theorem_7_1_security_communication
