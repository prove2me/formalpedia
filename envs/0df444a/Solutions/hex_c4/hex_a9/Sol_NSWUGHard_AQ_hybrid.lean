-- Prove2me | solution 1 for NSWUGHard.AQ.hybrid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:43:17.28391+00:00
-- url     : https://prove2.me/submissions/99aad9f8-5abc-445a-8c39-658f12b4185b

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.AQ.Common_pf
open Finset

lemma sum_prod_univ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, g i (x i) = ∏ i, ∑ j, g i j := by
  have := Finset.sum_prod_piFinset (Finset.univ : Finset κ) g
  rwa [Fintype.piFinset_univ] at this

lemma prod_two {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (F : Fin k → ℝ) :
    ∏ j, F j = F j1 * F j2 * ∏ j ∈ (univ.erase j1).erase j2, F j := by
  rw [← mul_prod_erase univ F (mem_univ j1),
    ← mul_prod_erase (univ.erase j1) F (mem_erase.2 ⟨h.symm, mem_univ j2⟩)]
  ring

lemma card_rest {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) : ((univ.erase j1).erase j2).card = k - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, mem_univ j2⟩), card_erase_of_mem (mem_univ j1),
    card_univ, Fintype.card_fin]
  omega

lemma mem_rest {k : ℕ} {j1 j2 j : Fin k} (hj : j ∈ (univ.erase j1).erase j2) : j ≠ j1 ∧ j ≠ j2 := by
  simp only [mem_erase, mem_univ, and_true] at hj
  exact ⟨hj.2, hj.1⟩

lemma card_pair {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (s t : Fin m) :
    ((univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t)).card : ℝ) = (m : ℝ) ^ (k - 2) := by
  rw [card_filter]; push_cast
  let φ : Fin k → Fin m → ℝ := fun j x =>
    if j = j1 then (if x = s then 1 else 0) else if j = j2 then (if x = t then 1 else 0) else 1
  have e : ∀ w : Fin k → Fin m, (if w j1 = s ∧ w j2 = t then (1 : ℝ) else 0) = ∏ j, φ j (w j) := by
    intro w
    rw [prod_two h, prod_eq_one (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2])]
    simp only [φ, if_true, if_neg (Ne.symm h)]
    split_ifs <;> simp_all
  simp_rw [e]
  rw [sum_prod_univ, prod_two h]
  have r : ∀ j ∈ (univ.erase j1).erase j2, ∑ x, φ j x = (m : ℝ) := by
    intro j hj; obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2]
  rw [prod_congr rfl r, prod_const, card_rest h]
  simp [φ, Ne.symm h]

/-- Single marginal of a law with constant pair marginals. -/
lemma pair_single {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c)
    (s : Fin m) :
    ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s), P w = (m : ℝ) * c := by
  rw [← Finset.sum_fiberwise (univ.filter (fun w : Fin k → Fin m => w j1 = s)) (fun w => w j2) P]
  have : ∀ t : Fin m, ∑ w ∈ (univ.filter (fun w : Fin k → Fin m => w j1 = s)).filter
      (fun w => w j2 = t), P w = c := by
    intro t; rw [filter_filter]; exact hp s t
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pair_total {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c) :
    ∑ w, P w = (m : ℝ) ^ 2 * c := by
  rw [← Finset.sum_fiberwise univ (fun w : Fin k → Fin m => w j1) P]
  simp only [pair_single h P c hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma two_indices {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
  intro h; simp [Fin.ext_iff] at h

lemma other_index {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, h] at e⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by simp [Fin.ext_iff] at e; exact e)⟩

end NSWUGHard.AQ.Common_pf

namespace NSWUGHard.AQ.Hybrid_pf
open NSWUGHard NSWUGHard.MS NSWUGHard.AQ.Common_pf Finset

variable {q k : ℕ}

/-- Functional form of "balanced + pairwise uniform" for a column law. -/
structure GoodLaw (q k : ℕ) (P : (Fin k → Fin (q + 1)) → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ P c
  sum1 : ∑ c, P c = 1
  single : ∀ (i : Fin k) (φ : Fin (q + 1) → ℝ), ∑ c, P c * φ (c i) = (∑ s, φ s) / ((q : ℝ) + 1)
  pair : ∀ (i j : Fin k), i ≠ j → ∀ (φ ψ : Fin (q + 1) → ℝ),
    ∑ c, P c * (φ (c i) * ψ (c j)) = (∑ s, φ s) * (∑ t, ψ t) / ((q : ℝ) + 1) ^ 2

lemma M_pos (q : ℕ) : (0 : ℝ) < (q : ℝ) + 1 := by positivity

lemma goodLaw_of_pair (hk : 2 ≤ k) (P : (Fin k → Fin (q + 1)) → ℝ) (h0 : ∀ c, 0 ≤ P c)
    (h1 : ∑ c, P c = 1)
    (hp : ∀ (i j : Fin k), i ≠ j → ∀ (φ ψ : Fin (q + 1) → ℝ),
      ∑ c, P c * (φ (c i) * ψ (c j)) = (∑ s, φ s) * (∑ t, ψ t) / ((q : ℝ) + 1) ^ 2) :
    GoodLaw q k P := by
  refine ⟨h0, h1, ?_, hp⟩
  intro i φ
  obtain ⟨j, hj⟩ := other_index hk i
  have := hp i j hj φ (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have := M_pos q
  push_cast
  field_simp

lemma goodLaw_nu (hk : 2 ≤ k) (ν : (Fin k → Fin (q + 1)) → ℝ) (hν0 : ∀ w, 0 ≤ ν w)
    (hνp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), ν w =
        1 / ((q : ℝ) + 1) ^ 2) :
    GoodLaw q k ν := by
  have h01 := two_indices hk
  have hν1 : ∑ w, ν w = 1 := by
    rw [pair_total h01 ν _ (hνp _ _ h01)]
    push_cast
    have := M_pos q
    field_simp
  refine goodLaw_of_pair hk ν hν0 hν1 ?_
  intro i j hij φ ψ
  have hexp : ∀ c : Fin k → Fin (q + 1), φ (c i) * ψ (c j) =
      ∑ s, ∑ t, if (c i = s ∧ c j = t) then φ s * ψ t else 0 := by
    intro c
    simp [ite_and, Finset.sum_ite_eq]
  calc ∑ c, ν c * (φ (c i) * ψ (c j))
      = ∑ s, ∑ t, φ s * ψ t *
          (∑ c ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w i = s ∧ w j = t), ν c) := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter]
        try rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
    _ = (∑ s, φ s) * (∑ t, ψ t) / ((q : ℝ) + 1) ^ 2 := by
        simp_rw [hνp i j hij, Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        ring

lemma card_col : (Fintype.card (Fin k → Fin (q + 1)) : ℝ) = ((q : ℝ) + 1) ^ k := by
  simp [Fintype.card_fun]

def U (q k : ℕ) : (Fin k → Fin (q + 1)) → ℝ := fun _ => 1 / ((q : ℝ) + 1) ^ k

lemma goodLaw_mu (hk : 2 ≤ k) : GoodLaw q k (U q k) := by
  have hM := M_pos q
  refine goodLaw_of_pair hk _ (fun _ => by unfold U; positivity) ?_ ?_
  · simp only [U, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_col]; field_simp
  · intro i j hij φ ψ
    let F : Fin k → Fin (q + 1) → ℝ := fun m => if m = i then φ else if m = j then ψ else fun _ => 1
    have key : ∀ c : Fin k → Fin (q + 1), φ (c i) * ψ (c j) = ∏ m, F m (c m) := by
      intro c
      rw [prod_two hij, prod_eq_one (fun m hm => by
        obtain ⟨h1, h2⟩ := mem_rest hm; simp [F, h1, h2])]
      simp [F, Ne.symm hij]
    have hprod : ∏ m, (∑ t, F m t) = (∑ s, φ s) * (∑ t, ψ t) * ((q : ℝ) + 1) ^ (k - 2) := by
      rw [prod_two hij]
      have r : ∀ m ∈ (univ.erase i).erase j, ∑ t, F m t = (q : ℝ) + 1 := by
        intro m hm; obtain ⟨h1, h2⟩ := mem_rest hm; simp [F, h1, h2]
      rw [prod_congr rfl r, prod_const, card_rest hij]
      simp [F, Ne.symm hij]
    simp_rw [key]
    simp only [U]
    rw [← Finset.mul_sum, sum_prod_univ, hprod]
    have hk2 : ((q : ℝ) + 1) ^ k = ((q : ℝ) + 1) ^ (k - 2) * ((q : ℝ) + 1) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hk2]
    field_simp

/-! ### Expectations under product column laws -/

def E {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (F : (Fin R → Fin k → Fin (q + 1)) → ℝ) : ℝ :=
  ∑ W, (∏ i, P i (W i)) * F W

def row {R : ℕ} (W : Fin R → Fin k → Fin (q + 1)) (j : Fin k) : Cube q R := fun i => W i j

lemma rowExp {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (hP : ∀ i, GoodLaw q k (P i))
    (j : Fin k) (F : Cube q R → ℝ) :
    ∑ W : Fin R → Fin k → Fin (q + 1), (∏ i, P i (W i)) * F (row W j) = cubeExp F := by
  have hF : ∀ W : Fin R → Fin k → Fin (q + 1), F (row W j) =
      ∑ y : Cube q R, (∏ i, if W i j = y i then (1 : ℝ) else 0) * F y := by
    intro W
    rw [Finset.sum_eq_single (row W j)]
    · simp [row]
    · intro y _ hy
      have : ∃ i, ¬ W i j = y i := by
        by_contra hc
        push_neg at hc
        exact hy (funext fun i => (hc i).symm)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
      simp
    · simp
  have hcol : ∀ (i : Fin R) (s : Fin (q + 1)),
      ∑ c : Fin k → Fin (q + 1), P i c * (if c j = s then (1 : ℝ) else 0) = 1 / ((q : ℝ) + 1) := by
    intro i s
    have := (hP i).single j (fun t => if t = s then (1 : ℝ) else 0)
    rw [this]
    simp
  calc ∑ W : Fin R → Fin k → Fin (q + 1), (∏ i, P i (W i)) * F (row W j)
      = ∑ y : Cube q R, F y * ∑ W : Fin R → Fin k → Fin (q + 1),
          ∏ i, (P i (W i) * (if W i j = y i then (1 : ℝ) else 0)) := by
        simp_rw [hF, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ y : Cube q R, F y * (1 / ((q : ℝ) + 1)) ^ R := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_prod_univ (fun i c => P i c * if c j = y i then (1 : ℝ) else 0)]
        simp_rw [hcol]
        simp
    _ = cubeExp F := by
        unfold cubeExp
        rw [← Finset.sum_mul]
        simp [Fintype.card_fun]
        ring

lemma allMu {R : ℕ} (g : Cube q R → ℝ) :
    ∑ W : Fin R → Fin k → Fin (q + 1), (∏ i : Fin R, U q k (W i)) *
      ∏ j : Fin k, g (fun i => W i j) = cubeExp g ^ k := by
  have hM := M_pos q
  have h1 : ∑ W : Fin R → Fin k → Fin (q + 1), ∏ j : Fin k, g (fun i => W i j) = (∑ y, g y) ^ k := by
    rw [← Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin R) (_ : Fin k) => Fin (q + 1))).symm
      (fun x : Fin k → Fin R → Fin (q + 1) => ∏ j, g (x j))]
    · rw [sum_prod_univ]
      simp
    · intro x; rfl
  simp only [U, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, h1]
  unfold cubeExp
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow, ← pow_mul, one_pow, mul_comm k R, div_pow, ← pow_mul]
  field_simp

/-! ### Averaging over one column -/

lemma sum_update_fiber {R : ℕ} (i0 : Fin R) (F : (Fin R → Fin k → Fin (q + 1)) → ℝ)
    (c d : Fin k → Fin (q + 1)) :
    ∑ W ∈ Finset.univ.filter (fun W : Fin R → Fin k → Fin (q + 1) => W i0 = d),
        F (Function.update W i0 c) =
      ∑ W ∈ Finset.univ.filter (fun W : Fin R → Fin k → Fin (q + 1) => W i0 = c), F W := by
  refine Finset.sum_nbij' (fun W => Function.update W i0 c) (fun W => Function.update W i0 d)
    ?_ ?_ ?_ ?_ ?_
  · intro W _; simp
  · intro W _; simp
  · intro W hW
    simp at hW
    simp [Function.update_idem, ← hW]
  · intro W hW
    simp at hW
    simp [Function.update_idem, ← hW]
  · intro W _; rfl

lemma avg_update {R : ℕ} (i0 : Fin R) (F : (Fin R → Fin k → Fin (q + 1)) → ℝ) :
    ∑ W, F W = (1 / ((q : ℝ) + 1) ^ k) *
      ∑ W : Fin R → Fin k → Fin (q + 1), ∑ c : Fin k → Fin (q + 1), F (Function.update W i0 c) := by
  have hM := M_pos q
  rw [Finset.sum_comm]
  have hc : ∀ c : Fin k → Fin (q + 1), ∑ W : Fin R → Fin k → Fin (q + 1), F (Function.update W i0 c) =
      ((q : ℝ) + 1) ^ k *
        ∑ W ∈ Finset.univ.filter (fun W : Fin R → Fin k → Fin (q + 1) => W i0 = c), F W := by
    intro c
    rw [← Finset.sum_fiberwise Finset.univ (fun W : Fin R → Fin k → Fin (q + 1) => W i0)
      (fun W => F (Function.update W i0 c))]
    simp_rw [sum_update_fiber i0 F c]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_col]
  simp_rw [hc, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise Finset.univ (fun W : Fin R → Fin k → Fin (q + 1) => W i0) F]
  field_simp

lemma prod_update_split {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (i0 : Fin R)
    (ν' : (Fin k → Fin (q + 1)) → ℝ) (W : Fin R → Fin k → Fin (q + 1)) :
    ∏ i, (Function.update P i0 ν') i (W i) =
      ν' (W i0) * ∏ i ∈ Finset.univ.erase i0, P i (W i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma r_update {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (i0 : Fin R)
    (W : Fin R → Fin k → Fin (q + 1)) (c : Fin k → Fin (q + 1)) :
    ∏ i ∈ Finset.univ.erase i0, P i (Function.update W i0 c i) =
      ∏ i ∈ Finset.univ.erase i0, P i (W i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma E_upd {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (i0 : Fin R)
    (ν' : (Fin k → Fin (q + 1)) → ℝ) (F : (Fin R → Fin k → Fin (q + 1)) → ℝ) :
    E (Function.update P i0 ν') F = (1 / ((q : ℝ) + 1) ^ k) * ∑ W : Fin R → Fin k → Fin (q + 1),
      (∏ i ∈ Finset.univ.erase i0, P i (W i)) *
        ∑ c : Fin k → Fin (q + 1), ν' c * F (Function.update W i0 c) := by
  unfold E
  rw [avg_update i0]
  congr 1
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prod_update_split, Function.update_self, r_update]
  ring

lemma row_update {R : ℕ} (W : Fin R → Fin k → Fin (q + 1)) (i0 : Fin R) (c : Fin k → Fin (q + 1))
    (j : Fin k) : row (Function.update W i0 c) j = Function.update (row W j) i0 (c j) := by
  funext i
  by_cases h : i = i0
  · subst h; simp [row]
  · simp [row, Function.update_of_ne h]

lemma avgAt_update {R : ℕ} (i0 : Fin R) (g : Cube q R → ℝ) (y : Cube q R) (t : Fin (q + 1)) :
    avgAt i0 g (Function.update y i0 t) = avgAt i0 g y := by
  unfold avgAt
  simp [Function.update_idem]

/-! ### Column algebra -/

def tri (t : Finset (Fin k)) : Finset (Fin k) :=
  if h : 3 ≤ t.card then Classical.choose (Finset.exists_subset_card_eq h) else ∅

lemma tri_spec (t : Finset (Fin k)) (h : 3 ≤ t.card) : tri t ⊆ t ∧ (tri t).card = 3 := by
  unfold tri; rw [dif_pos h]; exact Classical.choose_spec (Finset.exists_subset_card_eq h)

def T3 (k : ℕ) : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.filter
  (fun t => 3 ≤ t.card)

lemma card_T3 : ((T3 k).card : ℝ) ≤ 2 ^ k := by
  have : (T3 k).card ≤ 2 ^ k := by
    calc (T3 k).card ≤ (Finset.univ : Finset (Fin k)).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ k := by simp
  exact_mod_cast this

lemma low_term (P : (Fin k → Fin (q + 1)) → ℝ) (hP : GoodLaw q k P) (φ : Fin k → Fin (q + 1) → ℝ)
    (hφ : ∀ j, ∑ s, φ j s = 0) (t : Finset (Fin k)) (ht : t.card ≤ 2) :
    ∑ c, P c * ∏ j ∈ t, φ j (c j) = if t = ∅ then 1 else 0 := by
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero] at h; subst h; simp [hP.sum1]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.prod_singleton, Finset.singleton_ne_empty, if_false]
    rw [hP.single i (φ i), hφ]; simp
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
    have hne : ({i, j} : Finset (Fin k)) ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨i, by simp⟩
    rw [if_neg hne]
    simp only [Finset.prod_pair hij]
    rw [hP.pair i j hij (φ i) (φ j), hφ]; simp

lemma abs_prod_le (t s : Finset (Fin k)) (hs : s ⊆ t) (a : Fin k → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    |∏ j ∈ t, a j| ≤ |∏ j ∈ s, a j| := by
  rw [← Finset.prod_sdiff hs, abs_mul]
  have : |∏ j ∈ t \ s, a j| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => ha j)
  calc |∏ j ∈ t \ s, a j| * |∏ j ∈ s, a j| ≤ 1 * |∏ j ∈ s, a j| :=
        mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = _ := one_mul _

lemma colDiff (P Q : (Fin k → Fin (q + 1)) → ℝ) (hP : GoodLaw q k P) (hQ : GoodLaw q k Q)
    (A : Fin k → ℝ) (φ : Fin k → Fin (q + 1) → ℝ) (hφ : ∀ j, ∑ s, φ j s = 0)
    (hA : ∀ j, |A j| ≤ 1) (hφ1 : ∀ j s, |φ j s| ≤ 1) :
    |∑ c, P c * ∏ j, (A j + φ j (c j)) - ∑ c, Q c * ∏ j, (A j + φ j (c j))| ≤
      ∑ t ∈ T3 k, (∑ c, P c * |∏ j ∈ tri t, φ j (c j)| + ∑ c, Q c * |∏ j ∈ tri t, φ j (c j)|) := by
  have hexp : ∀ c : Fin k → Fin (q + 1), ∏ j, (A j + φ j (c j)) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ t, φ j (c j)) * ∏ j ∈ Finset.univ \ t, A j := by
    intro c
    rw [show (∏ j, (A j + φ j (c j))) = ∏ j, (φ j (c j) + A j) from
      Finset.prod_congr rfl fun j _ => add_comm _ _]
    exact Finset.prod_add _ _ _
  have hlaw : ∀ (P : (Fin k → Fin (q + 1)) → ℝ), ∑ c, P c * ∏ j, (A j + φ j (c j)) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Finset.univ \ t, A j) * ∑ c, P c * ∏ j ∈ t, φ j (c j) := by
    intro P
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hlaw P, hlaw Q, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Finset (Fin k) => 3 ≤ t.card)]
  have hlow : ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun t => ¬ 3 ≤ t.card),
      ((∏ j ∈ Finset.univ \ t, A j) * ∑ c, P c * ∏ j ∈ t, φ j (c j) -
        (∏ j ∈ Finset.univ \ t, A j) * ∑ c, Q c * ∏ j ∈ t, φ j (c j)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht2 : t.card ≤ 2 := by simp at ht; omega
    rw [low_term P hP φ hφ t ht2, low_term Q hQ φ hφ t ht2]; ring
  rw [hlow, add_zero]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t ht => ?_)
  have ht3 : 3 ≤ t.card := (Finset.mem_filter.1 ht).2
  have hsub := (tri_spec t ht3).1
  rw [← mul_sub, abs_mul]
  have hAp : |∏ j ∈ Finset.univ \ t, A j| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => hA j)
  have hD : |∑ c, P c * ∏ j ∈ t, φ j (c j) - ∑ c, Q c * ∏ j ∈ t, φ j (c j)| ≤
      ∑ c, P c * |∏ j ∈ tri t, φ j (c j)| + ∑ c, Q c * |∏ j ∈ tri t, φ j (c j)| := by
    refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_of_nonneg (hP.nonneg c)]
      exact mul_le_mul_of_nonneg_left
        (abs_prod_le t (tri t) hsub (fun j => φ j (c j)) (fun j => hφ1 j _)) (hP.nonneg c)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_of_nonneg (hQ.nonneg c)]
      exact mul_le_mul_of_nonneg_left
        (abs_prod_le t (tri t) hsub (fun j => φ j (c j)) (fun j => hφ1 j _)) (hQ.nonneg c)
  calc |∏ j ∈ Finset.univ \ t, A j| *
        |∑ c, P c * ∏ j ∈ t, φ j (c j) - ∑ c, Q c * ∏ j ∈ t, φ j (c j)|
      ≤ 1 * (∑ c, P c * |∏ j ∈ tri t, φ j (c j)| + ∑ c, Q c * |∏ j ∈ tri t, φ j (c j)|) :=
        mul_le_mul hAp hD (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### Cauchy–Schwarz and the triple bound -/

lemma wcs {α : Type} [Fintype α] (ρ : α → ℝ) (hρ : ∀ W, 0 ≤ ρ W) (x y : α → ℝ) :
    ∑ W, ρ W * (|x W| * |y W|) ≤ √(∑ W, ρ W * x W ^ 2) * √(∑ W, ρ W * y W ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun W => √(ρ W) * |x W|)
    (fun W => √(ρ W) * |y W|)
  have e1 : ∀ W, √(ρ W) * |x W| * (√(ρ W) * |y W|) = ρ W * (|x W| * |y W|) := by
    intro W
    have := Real.mul_self_sqrt (hρ W)
    calc √(ρ W) * |x W| * (√(ρ W) * |y W|) = (√(ρ W) * √(ρ W)) * (|x W| * |y W|) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (z : α → ℝ) W, (√(ρ W) * |z W|) ^ 2 = ρ W * z W ^ 2 := by
    intro z W
    rw [mul_pow, Real.sq_sqrt (hρ W), sq_abs]
  simp only [e1, e2] at this
  exact this

lemma triple {R : ℕ} (ρ : (Fin R → Fin k → Fin (q + 1)) → ℝ) (hρ0 : ∀ W, 0 ≤ ρ W)
    (hrow : ∀ (j : Fin k) (F : Cube q R → ℝ), ∑ W, ρ W * F (row W j) = cubeExp F)
    (b L H : Cube q R → ℝ) (hb : ∀ y, b y = L y + H y) (hb1 : ∀ y, |b y| ≤ 1)
    (ℓ h a : ℝ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hL : cubeExp (q := q) (fun y => L y ^ 4) ≤ ℓ ^ 4)
    (hH : cubeExp (q := q) (fun y => H y ^ 2) ≤ h ^ 2)
    (hA : cubeExp (q := q) (fun y => b y ^ 2) ≤ a ^ 2) (j1 j2 j3 : Fin k) :
    ∑ W, ρ W * |b (row W j1) * b (row W j2) * b (row W j3)| ≤ ℓ * a * √a + h * a := by
  have cubeExp_mono : ∀ f1 f2 : Cube q R → ℝ, (∀ y, f1 y ≤ f2 y) →
      cubeExp (q := q) f1 ≤ cubeExp (q := q) f2 := by
    intro f1 f2 hf
    unfold cubeExp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hf y) (by positivity)
  have hb4 : cubeExp (q := q) (fun y => b y ^ 4) ≤ a ^ 2 := by
    refine le_trans (cubeExp_mono _ _ fun y => ?_) hA
    have h1 := hb1 y
    have : b y ^ 2 ≤ 1 := by nlinarith [abs_nonneg (b y), sq_abs (b y)]
    nlinarith [sq_nonneg (b y)]
  have hpt : ∀ W, ρ W * |b (row W j1) * b (row W j2) * b (row W j3)| ≤
      ρ W * (|L (row W j1) * b (row W j2)| * |b (row W j3)|) +
        ρ W * (|H (row W j1)| * |b (row W j2)|) := by
    intro W
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hρ0 W)
    rw [hb (row W j1), abs_mul, abs_mul, abs_mul]
    have e1 := abs_add_le (L (row W j1)) (H (row W j1))
    have e3 := hb1 (row W j3)
    have : |L (row W j1) + H (row W j1)| * |b (row W j2)| * |b (row W j3)| ≤
        (|L (row W j1)| + |H (row W j1)|) * |b (row W j2)| * |b (row W j3)| := by
      gcongr
    calc _ ≤ _ := this
      _ = |L (row W j1)| * |b (row W j2)| * |b (row W j3)| +
          |H (row W j1)| * |b (row W j2)| * |b (row W j3)| := by ring
      _ ≤ |L (row W j1)| * |b (row W j2)| * |b (row W j3)| +
          |H (row W j1)| * |b (row W j2)| * 1 := by
        gcongr
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum fun W _ => hpt W) ?_
  rw [Finset.sum_add_distrib]
  have P1 : ∑ W, ρ W * (|L (row W j1) * b (row W j2)| * |b (row W j3)|) ≤ ℓ * a * √a := by
    refine le_trans (wcs ρ hρ0 (fun W => L (row W j1) * b (row W j2)) (fun W => b (row W j3)))
      ?_
    have q1 : ∑ W, ρ W * (L (row W j1) * b (row W j2)) ^ 2 ≤ ℓ ^ 2 * a := by
      have := wcs ρ hρ0 (fun W => L (row W j1) ^ 2) (fun W => b (row W j2) ^ 2)
      have e : ∀ W, ρ W * (|L (row W j1) ^ 2| * |b (row W j2) ^ 2|) =
          ρ W * (L (row W j1) * b (row W j2)) ^ 2 := by
        intro W; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; ring
      simp only [e] at this
      refine le_trans this ?_
      have eL : ∑ W, ρ W * (L (row W j1) ^ 2) ^ 2 = cubeExp (q := q) (fun y => L y ^ 4) := by
        rw [← hrow j1 (fun y => L y ^ 4)]
        refine Finset.sum_congr rfl fun W _ => ?_; ring
      have eb : ∑ W, ρ W * (b (row W j2) ^ 2) ^ 2 = cubeExp (q := q) (fun y => b y ^ 4) := by
        rw [← hrow j2 (fun y => b y ^ 4)]
        refine Finset.sum_congr rfl fun W _ => ?_; ring
      rw [eL, eb]
      have s1 : √(cubeExp (q := q) (fun y => L y ^ 4)) ≤ ℓ ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        calc _ ≤ ℓ ^ 4 := hL
          _ = _ := by ring
      have s2 : √(cubeExp (q := q) (fun y => b y ^ 4)) ≤ a := by
        rw [Real.sqrt_le_left ha]; exact hb4
      exact mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)
    have q2 : ∑ W, ρ W * b (row W j3) ^ 2 ≤ a ^ 2 := by
      rw [hrow j3 (fun y => b y ^ 2)]; exact hA
    have r1 : √(∑ W, ρ W * (L (row W j1) * b (row W j2)) ^ 2) ≤ ℓ * √a := by
      calc _ ≤ √(ℓ ^ 2 * a) := Real.sqrt_le_sqrt q1
        _ = ℓ * √a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hℓ]
    have r2 : √(∑ W, ρ W * b (row W j3) ^ 2) ≤ a := by
      calc _ ≤ √(a ^ 2) := Real.sqrt_le_sqrt q2
        _ = a := Real.sqrt_sq ha
    calc _ ≤ ℓ * √a * a := mul_le_mul r1 r2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have P2 : ∑ W, ρ W * (|H (row W j1)| * |b (row W j2)|) ≤ h * a := by
    refine le_trans (wcs ρ hρ0 (fun W => H (row W j1)) (fun W => b (row W j2))) ?_
    have r1 : √(∑ W, ρ W * H (row W j1) ^ 2) ≤ h := by
      rw [hrow j1 (fun y => H y ^ 2), Real.sqrt_le_left hh]; exact hH
    have r2 : √(∑ W, ρ W * b (row W j2) ^ 2) ≤ a := by
      rw [hrow j2 (fun y => b y ^ 2), Real.sqrt_le_left ha]; exact hA
    exact mul_le_mul r1 r2 (Real.sqrt_nonneg _) hh
  linarith

lemma triple3 {R : ℕ} (ρ : (Fin R → Fin k → Fin (q + 1)) → ℝ) (hρ0 : ∀ W, 0 ≤ ρ W)
    (hrow : ∀ (j : Fin k) (F : Cube q R → ℝ), ∑ W, ρ W * F (row W j) = cubeExp F)
    (b L H : Cube q R → ℝ) (hb : ∀ y, b y = L y + H y) (hb1 : ∀ y, |b y| ≤ 1)
    (ℓ h a : ℝ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hL : cubeExp (q := q) (fun y => L y ^ 4) ≤ ℓ ^ 4)
    (hH : cubeExp (q := q) (fun y => H y ^ 2) ≤ h ^ 2)
    (hA : cubeExp (q := q) (fun y => b y ^ 2) ≤ a ^ 2) (s : Finset (Fin k)) (hs : s.card = 3) :
    ∑ W, ρ W * |∏ j ∈ s, b (row W j)| ≤ ℓ * a * √a + h * a := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hs
  have e : ∀ W, ∏ j ∈ ({x, y, z} : Finset (Fin k)), b (row W j) =
      b (row W x) * b (row W y) * b (row W z) := by
    intro W
    rw [Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]; ring
  simp_rw [e]
  exact triple ρ hρ0 hrow b L H hb hb1 ℓ h a hℓ hh ha hL hH hA x y z

/-! ### One hybrid step -/

lemma step {R : ℕ} (P : Fin R → (Fin k → Fin (q + 1)) → ℝ) (hP : ∀ i, GoodLaw q k (P i))
    (ν μ : (Fin k → Fin (q + 1)) → ℝ)
    (hν : GoodLaw q k ν) (hμ : GoodLaw q k μ) (g : Cube q R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (i0 : Fin R) (L H : Cube q R → ℝ) (hsplit : ∀ y, g y - avgAt i0 g y = L y + H y)
    (ℓ h a : ℝ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hL : cubeExp (q := q) (fun y => L y ^ 4) ≤ ℓ ^ 4)
    (hH : cubeExp (q := q) (fun y => H y ^ 2) ≤ h ^ 2)
    (hA : cubeExp (q := q) (fun y => (g y - avgAt i0 g y) ^ 2) ≤ a ^ 2) :
    |E (Function.update P i0 ν) (fun W => ∏ j, g (row W j)) -
        E (Function.update P i0 μ) (fun W => ∏ j, g (row W j))| ≤
      2 ^ (k + 1) * (ℓ * a * √a + h * a) := by
  have hM := M_pos q
  set b : Cube q R → ℝ := fun y => g y - avgAt i0 g y with hbdef
  have avg01 : ∀ y, 0 ≤ avgAt i0 g y ∧ avgAt i0 g y ≤ 1 := by
    intro y
    unfold avgAt
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun t _ => (hg _).1) hM.le
    · rw [div_le_one hM]
      calc ∑ t : Fin (q + 1), g (Function.update y i0 t) ≤ ∑ _t : Fin (q + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (hg _).2
        _ = _ := by simp
  have hb1 : ∀ y, |b y| ≤ 1 := by
    intro y
    rw [abs_le]
    have := hg y; have := avg01 y
    constructor <;> simp only [hbdef] <;> linarith
  set T : (Fin R → Fin k → Fin (q + 1)) → ℝ := fun W =>
    ∑ t ∈ T3 k, |∏ j ∈ tri t, b (row W j)| with hTdef
  let A : (Fin R → Fin k → Fin (q + 1)) → Fin k → ℝ := fun W j => avgAt i0 g (row W j)
  let φ : (Fin R → Fin k → Fin (q + 1)) → Fin k → Fin (q + 1) → ℝ := fun W j s =>
    g (Function.update (row W j) i0 s) - avgAt i0 g (row W j)
  have hφ : ∀ W j, ∑ s, φ W j s = 0 := by
    intro W j
    simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold avgAt
    push_cast
    field_simp
    ring
  have hA1 : ∀ W j, |A W j| ≤ 1 := by
    intro W j; rw [abs_le]; have := avg01 (row W j); constructor <;> linarith
  have hφ1 : ∀ W j s, |φ W j s| ≤ 1 := by
    intro W j s
    rw [abs_le]; have := avg01 (row W j); have := hg (Function.update (row W j) i0 s)
    constructor <;> simp only [φ] <;> linarith
  have hΦ : ∀ W c, ∏ j, g (row (Function.update W i0 c) j) = ∏ j, (A W j + φ W j (c j)) := by
    intro W c
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [row_update]
    simp only [A, φ]
    ring
  have hbupd : ∀ W c j, b (row (Function.update W i0 c) j) = φ W j (c j) := by
    intro W c j
    simp only [hbdef, φ, row_update, avgAt_update]
  have hTupd : ∀ W c, T (Function.update W i0 c) = ∑ t ∈ T3 k, |∏ j ∈ tri t, φ W j (c j)| := by
    intro W c
    simp only [hTdef, hbupd]
  set r : (Fin R → Fin k → Fin (q + 1)) → ℝ := fun W => ∏ i ∈ Finset.univ.erase i0, P i (W i)
    with hrdef
  have hr0 : ∀ W, 0 ≤ r W := fun W => Finset.prod_nonneg fun i _ => (hP i).nonneg _
  have hcol : ∀ W, |∑ c, ν c * ∏ j, g (row (Function.update W i0 c) j) -
      ∑ c, μ c * ∏ j, g (row (Function.update W i0 c) j)| ≤
      ∑ c, ν c * T (Function.update W i0 c) + ∑ c, μ c * T (Function.update W i0 c) := by
    intro W
    simp_rw [hΦ W, hTupd W]
    refine le_trans (colDiff ν μ hν hμ (A W) (φ W) (hφ W) (hA1 W) (hφ1 W)) (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ)]
  have hdiff : E (Function.update P i0 ν) (fun W => ∏ j, g (row W j)) -
      E (Function.update P i0 μ) (fun W => ∏ j, g (row W j)) =
      (1 / ((q : ℝ) + 1) ^ k) * ∑ W, r W * (∑ c, ν c * ∏ j, g (row (Function.update W i0 c) j) -
        ∑ c, μ c * ∏ j, g (row (Function.update W i0 c) j)) := by
    rw [E_upd, E_upd, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  have hTsum : E (Function.update P i0 ν) T + E (Function.update P i0 μ) T =
      (1 / ((q : ℝ) + 1) ^ k) * ∑ W, r W * (∑ c, ν c * T (Function.update W i0 c) +
        ∑ c, μ c * T (Function.update W i0 c)) := by
    rw [E_upd, E_upd, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun W _ => ?_
    ring
  have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) ^ k := by positivity
  have hbound : |E (Function.update P i0 ν) (fun W => ∏ j, g (row W j)) -
      E (Function.update P i0 μ) (fun W => ∏ j, g (row W j))| ≤
      E (Function.update P i0 ν) T + E (Function.update P i0 μ) T := by
    rw [hdiff, hTsum, abs_mul, abs_of_pos hpos]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun W _ => ?_)
    rw [abs_mul, abs_of_nonneg (hr0 W)]
    exact mul_le_mul_of_nonneg_left (hcol W) (hr0 W)
  have hX : 0 ≤ ℓ * a * √a + h * a := by positivity
  have hET : ∀ (ν' : (Fin k → Fin (q + 1)) → ℝ), GoodLaw q k ν' →
      E (Function.update P i0 ν') T ≤ 2 ^ k * (ℓ * a * √a + h * a) := by
    intro ν' hν'
    have hQ : ∀ i, GoodLaw q k ((Function.update P i0 ν') i) := by
      intro i
      by_cases hik : i = i0
      · subst hik; simp only [Function.update_self]; exact hν'
      · rw [Function.update_of_ne hik]; exact hP i
    have hρ0 : ∀ W : Fin R → Fin k → Fin (q + 1), 0 ≤ ∏ i, (Function.update P i0 ν') i (W i) :=
      fun W => Finset.prod_nonneg fun i _ => (hQ i).nonneg _
    have hrow := rowExp (Function.update P i0 ν') hQ
    unfold E
    simp only [hTdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t ∈ T3 k, ∑ W, (∏ i, (Function.update P i0 ν') i (W i)) * |∏ j ∈ tri t, b (row W j)|
        ≤ ∑ t ∈ T3 k, (ℓ * a * √a + h * a) := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact triple3 (fun W => ∏ i, (Function.update P i0 ν') i (W i)) hρ0 hrow b L H hsplit
            hb1 ℓ h a hℓ hh ha hL hH hA (tri t) (tri_spec t (Finset.mem_filter.1 ht).2).2
      _ = ((T3 k).card : ℝ) * (ℓ * a * √a + h * a) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ k * (ℓ * a * √a + h * a) := mul_le_mul_of_nonneg_right card_T3 hX
  have h1 := hET ν hν
  have h2 := hET μ hμ
  have : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  rw [this]
  linarith

/-! ### The hybrid argument -/

theorem hybrid_main {R : ℕ} (hk : 2 ≤ k) (ν : (Fin k → Fin (q + 1)) → ℝ) (hν : GoodLaw q k ν)
    (g : Cube q R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube q R → ℝ) (hsplit : ∀ i y, g y - avgAt i g y = Lf i y + Hf i y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hh : ∀ i, 0 ≤ h i) (ha : ∀ i, 0 ≤ a i)
    (hL : ∀ i, cubeExp (q := q) (fun y => Lf i y ^ 4) ≤ ℓ i ^ 4)
    (hH : ∀ i, cubeExp (q := q) (fun y => Hf i y ^ 2) ≤ h i ^ 2)
    (hA : ∀ i, cubeExp (q := q) (fun y => (g y - avgAt i g y) ^ 2) ≤ a i ^ 2) :
    |∑ W : Fin R → Fin k → Fin (q + 1), (∏ i : Fin R, ν (W i)) * ∏ j : Fin k, g (fun i => W i j) -
        cubeExp (q := q) g ^ k| ≤
      2 ^ (k + 1) * ∑ i : Fin R, (ℓ i * a i * Real.sqrt (a i) + h i * a i) := by
  let μ : (Fin k → Fin (q + 1)) → ℝ := U q k
  let Hk : ℕ → Fin R → (Fin k → Fin (q + 1)) → ℝ := fun m i => if (i : ℕ) < m then μ else ν
  let f : ℕ → ℝ := fun m => E (Hk m) (fun W => ∏ j, g (row W j))
  have hHk : ∀ m i, GoodLaw q k (Hk m i) := by
    intro m i; simp only [Hk]; split_ifs
    · exact goodLaw_mu hk
    · exact hν
  have f0 : f 0 = ∑ W : Fin R → Fin k → Fin (q + 1), (∏ i : Fin R, ν (W i)) *
      ∏ j : Fin k, g (fun i => W i j) := by
    simp [f, E, Hk]
    rfl
  have fR : f R = cubeExp (q := q) g ^ k := by
    have : Hk R = fun _ => μ := by
      funext i; simp [Hk, i.isLt]
    simp only [f, this, E]
    exact allMu g
  have hstep : ∀ i : Fin R, |f i - f (i + 1)| ≤
      2 ^ (k + 1) * (ℓ i * a i * √(a i) + h i * a i) := by
    intro i0
    have e1 : Hk i0 = Function.update (Hk i0) i0 ν := by
      funext i
      by_cases hik : i = i0
      · subst hik; simp [Hk]
      · rw [Function.update_of_ne hik]
    have e2 : Hk (i0 + 1) = Function.update (Hk i0) i0 μ := by
      funext i
      by_cases hik : i = i0
      · subst hik; simp [Hk]
      · rw [Function.update_of_ne hik]
        have : (i : ℕ) ≠ i0 := fun e => hik (Fin.ext e)
        simp only [Hk]
        split_ifs <;> first | rfl | omega
    have := step (Hk i0) (hHk i0) ν μ hν (goodLaw_mu hk) g hg i0 (Lf i0) (Hf i0) (hsplit i0)
      (ℓ i0) (h i0) (a i0) (hℓ i0) (hh i0) (ha i0) (hL i0) (hH i0) (hA i0)
    rw [← e1, ← e2] at this
    exact this
  rw [← f0, ← fR]
  have tele : f 0 - f R = ∑ i : Fin R, (f i - f (i + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1)) R, Finset.sum_range_sub']
  rw [tele]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hstep i

end NSWUGHard.AQ.Hybrid_pf

open NSWUGHard NSWUGHard.MS in
theorem solution {q k R : ℕ} (hk : 2 ≤ k) (ν : (Fin k → Fin (q + 1)) → ℝ) (hν0 : ∀ w, 0 ≤ ν w)
    (hνp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), ν w =
        1 / ((q : ℝ) + 1) ^ 2)
    (g : Cube q R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube q R → ℝ) (hsplit : ∀ i y, g y - MS.avgAt i g y = Lf i y + Hf i y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hh : ∀ i, 0 ≤ h i) (ha : ∀ i, 0 ≤ a i)
    (hL : ∀ i, cubeExp (q := q) (fun y => Lf i y ^ 4) ≤ ℓ i ^ 4)
    (hH : ∀ i, cubeExp (q := q) (fun y => Hf i y ^ 2) ≤ h i ^ 2)
    (hA : ∀ i, cubeExp (q := q) (fun y => (g y - MS.avgAt i g y) ^ 2) ≤ a i ^ 2) :
    |∑ W : Fin R → Fin k → Fin (q + 1), (∏ i : Fin R, ν (W i)) * ∏ j : Fin k, g (fun i => W i j) -
        cubeExp (q := q) g ^ k| ≤
      2 ^ (k + 1) * ∑ i : Fin R, (ℓ i * a i * Real.sqrt (a i) + h i * a i) :=
  NSWUGHard.AQ.Hybrid_pf.hybrid_main hk ν (NSWUGHard.AQ.Hybrid_pf.goodLaw_nu hk ν hν0 hνp) g hg
    Lf Hf hsplit ℓ h a hℓ hh ha hL hH hA
