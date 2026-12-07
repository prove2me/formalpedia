-- Prove2me | solution 1 for CityROM.merkle_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:35.617779+00:00
-- url     : https://prove2.me/submissions/f27b3f48-1011-452c-8a3a-ece522a59ba4

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

open Classical

/-- Real indicator. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_sub_le (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  unfold ind; split_ifs <;> simp_all
lemma ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then (1:ℝ) else 0 := by
  by_cases h : p <;> simp [ind, h]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  rw [prob_eq_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc (∑ ω, ind (E ω)) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
      _ = Fintype.card Ω := by simp

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  rw [prob_eq_sum, prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_mono (h ω))
    (Nat.cast_nonneg _)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_or_le _ _)
    (Nat.cast_nonneg _)

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E - prob F ≤ prob (fun ω => E ω ∧ ¬ F ω) := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_sub_le _ _)
    (Nat.cast_nonneg _)

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Prop) :
    prob (fun _ : Ω => p) = ind p := by
  rw [prob_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

/-- Average of values bounded by `c` is bounded by `c`. -/
lemma avg_le {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) :
    (∑ a, f a) / Fintype.card α ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc (∑ a, f a) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by simp [mul_comm]

lemma prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => E (a, b)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]; exact avg_le _ c hc h

/-- Splitting a uniform function at one coordinate. -/
lemma sum_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (g : (I → R) → ℝ) (hg : ∀ f w, g (Function.update f i w) = g f) (v : R) :
    ∑ f : I → R, ind (f i = v) * g f = (∑ f : I → R, g f) / Fintype.card R := by
  have key : ∀ v', ∑ f : I → R, ind (f i = v') * g f = ∑ f : I → R, ind (f i = v) * g f := by
    intro v'
    let φ : (I → R) ≃ (I → R) :=
      { toFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        invFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← Equiv.sum_comp φ]
    apply Finset.sum_congr rfl
    intro f _
    simp only [φ, Equiv.coe_fn_mk, Function.update_self, hg]
    congr 1
    apply ind_congr
    constructor
    · intro h
      have := congrArg (Equiv.swap v v') h
      simpa using this
    · intro h; rw [h]; simp
  have hsum : ∑ f : I → R, g f = ∑ v' : R, ∑ f : I → R, ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : R, ind (f i = v') = 1 := by
      unfold ind
      rw [Finset.sum_ite_eq]; simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card R : ℝ) ≠ 0 := by
    haveI : Nonempty R := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := R))
  field_simp

lemma prob_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (G : (I → R) → R → Prop) (hG : ∀ f w v, G (Function.update f i w) v ↔ G f v) :
    prob (fun f => G f (f i)) = (∑ v, prob (fun f => G f v)) / Fintype.card R := by
  simp only [prob_eq_sum]
  have h1 : ∀ f : I → R, ind (G f (f i)) = ∑ v : R, ind (f i = v) * ind (G f v) := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [fun v => sum_split i (fun f => ind (G f v)) (fun f w => ind_congr (hG f w v)) v]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

lemma sum_ind_le_card {R : Type} [Fintype R] [DecidableEq R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : (∑ v : R, ind (P v)) ≤ s.card := by
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        simp only [ind_eq_ite]; simp

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section MSec

variable {D R : Type}

/-- Queried points followed by the output. -/
def pts (H : D → R) : OComp D R D → List D
  | .ret a => [a]
  | .query z k => z :: pts H (k (H z))

lemma pts_length (H : D → R) (c : OComp D R D) : ∀ n, c.Bounded n → (pts H c).length ≤ n + 1 := by
  induction c with
  | ret a => intros; simp [pts]
  | query z k ih =>
    intro n hb
    rw [bounded_query'] at hb
    have := ih (H z) (n - 1) (hb.2 _)
    simp only [pts, List.length_cons]; omega
where
  bounded_query' {α : Type} (x : D) (k : R → OComp D R α) (n : ℕ) :
      (OComp.query x k).Bounded n ↔ 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := by
    simp [OComp.Bounded, OComp.NumQ]

lemma eval_mem_pts (H : D → R) (c : OComp D R D) : c.eval H ∈ pts H c := by
  induction c with
  | ret a => simp [pts, OComp.eval]
  | query z k ih => simp only [pts, OComp.eval]; exact List.mem_cons_of_mem _ (ih _)

lemma pts_take (H H' : D → R) (c : OComp D R D) : ∀ t,
    (∀ u ∈ (pts H c).take t, H u = H' u) → (pts H c).take (t + 1) = (pts H' c).take (t + 1) := by
  induction c with
  | ret a => intros; simp [pts]
  | query z k ih =>
    intro t h
    cases t with
    | zero => simp [pts]
    | succ t =>
      simp only [pts, List.take_succ_cons] at h ⊢
      have hz : H z = H' z := h z (by simp)
      rw [← hz]
      congr 1
      exact ih (H z) t (fun u hu => h u (by simp [hu]))

lemma prob_exists_range_le {Ω : Type*} [Fintype Ω] (S : ℕ → Ω → Prop) (N : ℕ) :
    prob (fun w => ∃ t < N, S t w) ≤ ∑ t ∈ Finset.range N, prob (S t) := by
  induction N with
  | zero => simp [prob_eq_sum, ind_of_not]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine le_trans (prob_mono (F := fun w => (∃ t < N, S t w) ∨ S N w) ?_) ?_
    · rintro w ⟨t, ht, hs⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · exact Or.inl ⟨t, h, hs⟩
      · subst h; exact Or.inr hs
    · exact le_trans (prob_or_le _ _) (by linarith)

lemma prob_le_of_inj {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] (S : Ω → Prop)
    (F : Ω → Finset X) (K : ℕ) (hK : 0 < K) (hF : ∀ w, S w → K ≤ (F w).card)
    (Φ : Ω → X → Ω)
    (hinj : ∀ w1 z1 w2 z2, S w1 → z1 ∈ F w1 → S w2 → z2 ∈ F w2 → Φ w1 z1 = Φ w2 z2 →
      w1 = w2 ∧ z1 = z2) :
    prob S ≤ 1 / K := by
  let s : Finset ((_ : Ω) × X) := (Finset.univ.filter S).sigma F
  have hcard : s.card ≤ (Finset.univ : Finset Ω).card := by
    apply Finset.card_le_card_of_injOn (fun p => Φ p.1 p.2)
    · intro p _; simp
    · rintro ⟨w1, z1⟩ h1 ⟨w2, z2⟩ h2 he
      simp only [s, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq, Finset.mem_coe] at h1 h2
      obtain ⟨e1, e2⟩ := hinj w1 z1 w2 z2 h1.1 h1.2 h2.1 h2.2 he
      subst e1; subst e2; rfl
  have hs : (Finset.univ.filter S).card * K ≤ s.card := by
    rw [Finset.card_sigma]
    calc (Finset.univ.filter S).card * K = ∑ _w ∈ Finset.univ.filter S, K := by simp
      _ ≤ ∑ w ∈ Finset.univ.filter S, (F w).card :=
        Finset.sum_le_sum fun w hw => hF w (Finset.mem_filter.mp hw).2
  have hsum : (∑ w, ind (S w)) = ((Finset.univ.filter S).card : ℝ) := by
    simp only [ind_eq_ite]; rw [Finset.sum_boole]
  rw [prob_eq_sum, hsum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp [h0]
  · rw [div_le_div_iff₀ (by exact_mod_cast h0) (by exact_mod_cast hK)]
    have : (Finset.univ.filter S).card * K ≤ Fintype.card Ω := by
      have := le_trans hs hcard; simpa using this
    simp only [one_mul]
    exact_mod_cast this

/-- Apply an involution of `D` to a Merkle-puzzle coin tuple. -/
def mact {Ωe : Type} {n : ℕ} (σ : D → D) (w : Ωe × (Fin n → D) × (Fin n → D) × (D → R)) :
    Ωe × (Fin n → D) × (Fin n → D) × (D → R) :=
  (w.1, σ ∘ w.2.1, σ ∘ w.2.2.1, w.2.2.2 ∘ σ)

lemma mpMatch_congr [DecidableEq R] {n : ℕ} (H H' : D → R) (a : Fin n → R) (y y' : Fin n → D)
    (h : ∀ j, H' (y' j) = H (y j)) : mpMatch H' a y' = mpMatch H a y := by
  unfold mpMatch; simp only [h]

lemma transcript_act [DecidableEq R] {n : ℕ} (σ : D → D) (hσ : ∀ u, σ (σ u) = u)
    (H : D → R) (x y : Fin n → D) :
    mpTranscript (H ∘ σ) (σ ∘ x) (σ ∘ y) = mpTranscript H x y := by
  have hm : mpMsg (H ∘ σ) (σ ∘ x) = mpMsg H x := by
    funext i; simp [mpMsg, hσ]
  unfold mpTranscript
  rw [hm, mpMatch_congr H (H ∘ σ) (mpMsg H x) y (σ ∘ y) (fun j => by simp [hσ])]

theorem merkle_secure_proof [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] {n : ℕ}
    (q : ℕ) (hq : q < Fintype.card D)
    (E : OAdv ((Fin n → R) × Option (Fin n)) D R D) (hE : E.Bounded q) :
    mpEve E ≤ ((q : ℝ) + 1) / ((Fintype.card D : ℝ) - q) := by
  unfold mpEve
  let Ω := E.Ω × (Fin n → D) × (Fin n → D) × (D → R)
  let T : Ω → (Fin n → R) × Option (Fin n) := fun w => mpTranscript w.2.2.2 w.2.1 w.2.2.1
  let P : Ω → List D := fun w => pts w.2.2.2 (E.comp w.1 (T w))
  let S : ℕ → Ω → Prop := fun t w =>
    ∃ i, (T w).2 = some i ∧ w.2.1 i ∈ (P w).take (t + 1) ∧ w.2.1 i ∉ (P w).take t
  have hPlen : ∀ w, (P w).length ≤ q + 1 := fun w => pts_length _ _ q (hE _ _)
  -- win ⇒ some first hit
  have hwin : ∀ w : Ω, (∃ i, (T w).2 = some i ∧ (E.comp w.1 (T w)).eval w.2.2.2 = w.2.1 i) →
      ∃ t < q + 1, S t w := by
    rintro w ⟨i, hi, he⟩
    have hmem : w.2.1 i ∈ P w := he ▸ eval_mem_pts _ _
    have hex : ∃ t, w.2.1 i ∈ (P w).take (t + 1) :=
      ⟨q, by rw [List.take_of_length_le (hPlen w)]; exact hmem⟩
    refine ⟨Nat.find hex, ?_, i, hi, Nat.find_spec hex, ?_⟩
    · have := Nat.find_min' hex (show w.2.1 i ∈ (P w).take (q + 1) by
        rw [List.take_of_length_le (hPlen w)]; exact hmem)
      omega
    · intro hm
      cases ht : Nat.find hex with
      | zero => rw [ht] at hm; simp at hm
      | succ t' =>
        rw [ht] at hm
        have := Nat.find_min hex (show t' < Nat.find hex by omega)
        exact this hm
  refine le_trans (prob_mono hwin) ?_
  refine le_trans (prob_exists_range_le S (q + 1)) ?_
  have hDq : (0 : ℝ) < (Fintype.card D : ℝ) - q := by
    have : (q : ℝ) < Fintype.card D := by exact_mod_cast hq
    linarith
  have hSt : ∀ t ∈ Finset.range (q + 1), prob (S t) ≤ 1 / ((Fintype.card D : ℝ) - q) := by
    intro t ht
    have ht' : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hK : 0 < Fintype.card D - t := by omega
    have hcast : ((Fintype.card D - t : ℕ) : ℝ) = (Fintype.card D : ℝ) - t := by
      rw [Nat.cast_sub (by omega)]
    refine le_trans (prob_le_of_inj (S t) (fun w => Finset.univ.filter (fun z => z ∉ (P w).take t))
      (Fintype.card D - t) hK ?_ (fun w z =>
        mact (Equiv.swap ((((T w).2).map w.2.1).getD z) z) w) ?_) ?_
    · -- many choices of z
      intro w _
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset D)) (fun z => z ∈ (P w).take t)
      have h2 : (Finset.univ.filter (fun z => z ∈ (P w).take t)).card ≤ t := by
        calc _ ≤ ((P w).take t).toFinset.card := by
              apply Finset.card_le_card; intro z hz; simpa using hz
          _ ≤ ((P w).take t).length := List.toFinset_card_le _
          _ ≤ t := List.length_take_le _ _
      simp only [Finset.card_univ] at h1
      omega
    · -- injectivity
      have key : ∀ w z, S t w → z ∈ Finset.univ.filter (fun z => z ∉ (P w).take t) →
          ∃ i a, (T w).2 = some i ∧ a = w.2.1 i ∧
            (T (mact (Equiv.swap a z) w)).2 = some i ∧
            (mact (Equiv.swap a z) w).2.1 i = z ∧
            (P (mact (Equiv.swap a z) w))[t]? = some a ∧
            (((T w).2).map w.2.1).getD z = a := by
        rintro w z ⟨i, hi, h1, h2⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨i, w.2.1 i, hi, rfl, ?_, ?_, ?_, ?_⟩
        · have := transcript_act (Equiv.swap (w.2.1 i) z) (fun u => by simp) w.2.2.2 w.2.1 w.2.2.1
          simp only [T, mact]; rw [this]; exact hi
        · simp [mact]
        · have hT : T (mact (Equiv.swap (w.2.1 i) z) w) = T w :=
            transcript_act (Equiv.swap (w.2.1 i) z) (fun u => by simp) w.2.2.2 w.2.1 w.2.2.1
          have htk : (P w).take (t + 1) = (P (mact (Equiv.swap (w.2.1 i) z) w)).take (t + 1) := by
            simp only [P]
            rw [hT]
            apply pts_take
            intro u hu
            simp only [mact, Function.comp]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · intro e; subst e; exact h2 hu
            · intro e; subst e; exact hz hu
          have hget : (P w)[t]? = some (w.2.1 i) := by
            rw [List.take_add_one, List.mem_append] at h1
            rcases h1 with h1 | h1
            · exact absurd h1 h2
            · cases hh : (P w)[t]? with
              | none => rw [hh] at h1; simp at h1
              | some v => rw [hh] at h1; simp at h1; rw [h1]
          have : ((P (mact (Equiv.swap (w.2.1 i) z) w)).take (t + 1))[t]? = some (w.2.1 i) := by
            rw [← htk, List.getElem?_take]; simp [hget]
          simpa using this
        · simp [hi]
      intro w1 z1 w2 z2 hs1 hz1 hs2 hz2 he
      obtain ⟨i1, a1, hi1, ha1, hT1, hx1, hP1, hg1⟩ := key w1 z1 hs1 hz1
      obtain ⟨i2, a2, hi2, ha2, hT2, hx2, hP2, hg2⟩ := key w2 z2 hs2 hz2
      rw [hg1, hg2] at he
      rw [he] at hT1 hx1 hP1
      rw [hT2] at hT1
      simp only [Option.some.injEq] at hT1
      subst hT1
      have hz : z1 = z2 := by rw [← hx1, hx2]
      subst hz
      rw [hP2] at hP1
      simp only [Option.some.injEq] at hP1
      subst hP1
      refine ⟨?_, rfl⟩
      have inv : ∀ (σ : Equiv.Perm D) (w : Ω), (∀ u, σ (σ u) = u) → mact σ (mact σ w) = w := by
        intro σ w hσ
        obtain ⟨a, b, c, d⟩ := w
        simp only [mact, Prod.mk.injEq, true_and]
        refine ⟨?_, ?_, ?_⟩ <;> funext u <;> simp [hσ]
      rw [← inv (Equiv.swap a2 z1) w1 (fun u => by simp), he,
        inv (Equiv.swap a2 z1) w2 (fun u => by simp)]
    · rw [hcast]
      apply one_div_le_one_div_of_le
      · have : (t : ℝ) ≤ q := by exact_mod_cast ht'
        linarith
      · have : (t : ℝ) ≤ q := by exact_mod_cast ht'
        linarith
  refine le_trans (Finset.sum_le_sum hSt) ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [mul_one_div]

end MSec

end CityROM

open CityROM in
theorem solution {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    {n : ℕ} (q : ℕ) (hq : q < Fintype.card D)
    (E : OAdv ((Fin n → R) × Option (Fin n)) D R D) (hE : E.Bounded q) :
    mpEve E ≤ ((q : ℝ) + 1) / ((Fintype.card D : ℝ) - q) :=
  merkle_secure_proof q hq E hE
