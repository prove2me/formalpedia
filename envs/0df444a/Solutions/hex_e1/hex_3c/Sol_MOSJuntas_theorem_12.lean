-- Prove2me | solution 1 for MOSJuntas.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:30:06.354486+00:00
-- url     : https://prove2.me/submissions/08dc326d-65b1-4afb-aa8e-a03fdc858ba1

import Mathlib

open scoped BigOperators
open Finset

namespace MOSJ

variable {n : ℕ}

def sg (b : Bool) : ℤ := if b then -1 else 1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

/-- the ±1 character on coordinates `S` -/
def chi (S : Finset (Fin n)) (x : Fin n → Bool) : ℤ := ∏ i, (if i ∈ S ∧ x i = true then -1 else 1)

theorem chi_eq (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = ∏ i ∈ S, (if x i then (-1 : ℤ) else 1) := by
  unfold chi
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => i ∈ S)]
  have h1 : ∏ i ∈ univ.filter (fun i => i ∉ S), (if i ∈ S ∧ x i = true then (-1:ℤ) else 1) = 1 :=
    Finset.prod_eq_one (fun i hi => by simp at hi; simp [hi])
  rw [h1, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.prod_congr rfl (fun i hi => by simp [hi])

theorem chi_pm (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x = 1 ∨ chi S x = -1 := by
  unfold chi
  refine Finset.prod_induction _ (fun v => v = 1 ∨ v = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · intro i _; split_ifs <;> simp

theorem chi_sq (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x * chi S x = 1 := by
  rcases chi_pm S x with h | h <;> rw [h] <;> norm_num

theorem chi_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> cases x i <;> simp [hs, ht, Finset.mem_symmDiff]

theorem chi_empty (x : Fin n → Bool) : chi ∅ x = 1 := by simp [chi]

theorem sum_chi (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x = if S = ∅ then (2:ℤ) ^ n else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun i b => (if i ∈ S ∧ b = true then (-1:ℤ) else 1))]
  simp only [Fintype.sum_bool]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- dual orthogonality / Fourier inversion kernel -/
theorem sum_chi_chi (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2:ℤ) ^ n else 0 := by
  have e : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (sg (x i) * sg (y i)) := by
    intro S
    rw [chi_eq, chi_eq, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [e]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    simp [sg_sq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    revert hi; cases x i <;> cases y i <;> simp [sg]

/-- unnormalised Fourier coefficient -/
def coef (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℤ := ∑ x, chi S x * sg (g x)

theorem inversion (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), coef g S * chi S x = (2:ℤ) ^ n * sg (g x) := by
  unfold coef
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ S : Finset (Fin n), chi S y * sg (g y) * chi S x
      = sg (g y) * (if y = x then (2:ℤ) ^ n else 0) := by
    intro y
    rw [← sum_chi_chi y x, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  simp_rw [this]
  simp [mul_comm]

theorem card_symmDiff_add (A B : Finset (Fin n)) :
    (symmDiff A B).card + A.card + B.card ≤ 2 * n := by
  have h1 : symmDiff A B ⊆ (A ∪ B) \ (A ∩ B) := by
    intro i; simp [Finset.mem_symmDiff]; tauto
  have h2 := Finset.card_le_card h1
  rw [Finset.card_sdiff_of_subset Finset.inter_subset_union] at h2
  have h3 := Finset.card_union_add_card_inter A B
  have h4 : (A ∪ B).card ≤ n := by
    simpa using Finset.card_le_univ (A ∪ B)
  have h5 : (A ∩ B).card ≤ (A ∪ B).card := Finset.card_le_card Finset.inter_subset_union
  omega


theorem sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by
  cases a <;> cases b <;> simp [sg] at h ⊢

theorem coef_symmDiff (g : (Fin n → Bool) → Bool) (S U : Finset (Fin n)) :
    coef g (symmDiff S U) = ∑ x, chi S x * (chi U x * sg (g x)) := by
  unfold coef
  exact Finset.sum_congr rfl (fun x _ => by rw [← chi_mul]; ring)

/-- `Σ_S ĉ(S) ĉ(S Δ U) = 2^n Σ_x χ_U(x)`. -/
theorem conv_identity (g : (Fin n → Bool) → Bool) (U : Finset (Fin n)) :
    ∑ S : Finset (Fin n), coef g S * coef g (symmDiff S U)
      = (2:ℤ) ^ n * ∑ x : Fin n → Bool, chi U x := by
  simp_rw [coef_symmDiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have := inversion g x
  calc ∑ S : Finset (Fin n), coef g S * (chi S x * (chi U x * sg (g x)))
      = (∑ S : Finset (Fin n), coef g S * chi S x) * (chi U x * sg (g x)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun S _ => by ring)
    _ = (2:ℤ) ^ n * chi U x * (sg (g x) * sg (g x)) := by rw [this]; ring
    _ = (2:ℤ) ^ n * chi U x := by rw [sg_sq, mul_one]

/-- MOS Theorem 13 (with the implicit hypothesis that `g` is nonconstant). -/
theorem thm13 {t : ℕ} (g : (Fin n → Bool) → Bool) (hnc : ∃ x y, g x ≠ g y)
    (hb : coef g ∅ ≠ 0) (hS : ∀ S : Finset (Fin n), 0 < S.card → S.card < t → coef g S = 0) :
    3 * t ≤ 2 * n := by
  by_contra hlt
  push Not at hlt
  -- a nonzero coefficient at a nonempty set
  obtain ⟨U, hU0, hU⟩ : ∃ U : Finset (Fin n), U ≠ ∅ ∧ coef g U ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, y, hxy⟩ := hnc
    have hc : ∀ z, (2:ℤ) ^ n * sg (g z) = coef g ∅ := by
      intro z
      rw [← inversion g z, Fintype.sum_eq_single ∅ (fun S hS => by rw [hno S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]),
        chi_empty, mul_one]
    have := (hc x).trans (hc y).symm
    exact hxy (sg_inj (mul_left_cancel₀ (by positivity) this))
  have hUt : t ≤ U.card := by
    by_contra h; push Not at h
    exact hU (hS U (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)) h)
  have key := conv_identity g U
  rw [sum_chi, if_neg hU0, mul_zero] at key
  rw [Fintype.sum_eq_add ∅ U (Ne.symm hU0)] at key
  · rw [show symmDiff (∅ : Finset (Fin n)) U = U by simp,
      show symmDiff U U = (∅ : Finset (Fin n)) by simp] at key
    have : 2 * (coef g ∅ * coef g U) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · norm_num at h
    · exact (mul_ne_zero hb hU) h
  · rintro S ⟨hS0, hSU⟩
    by_cases h1 : coef g S = 0
    · rw [h1, zero_mul]
    by_cases h2 : coef g (symmDiff S U) = 0
    · rw [h2, mul_zero]
    exfalso
    have hSt : t ≤ S.card := by
      by_contra h; push Not at h
      exact h1 (hS S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)) h)
    have hD0 : symmDiff S U ≠ ∅ := by
      intro h; exact hSU (symmDiff_eq_bot.mp h)
    have hDt : t ≤ (symmDiff S U).card := by
      by_contra h; push Not at h
      exact h2 (hS _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD0)) h)
    have hb2 := card_symmDiff_add S (symmDiff S U)
    rw [symmDiff_symmDiff_cancel_left] at hb2
    omega


/-! ### Theorem 12 -/

def ind (V : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ V)
def supp (x : Fin n → Bool) : Finset (Fin n) := univ.filter (fun i => x i = true)

theorem ind_supp (x : Fin n → Bool) : ind (supp x) = x := by
  funext i; simp [ind, supp]

theorem supp_ind (V : Finset (Fin n)) : supp (ind V) = V := by
  ext i; simp [ind, supp]

/-- vanishing coefficients below `t` make every subcube `{x : supp x ⊆ U}` of codimension `< t`
balanced. -/
theorem subcube_balanced {t : ℕ} (g : (Fin n → Bool) → Bool)
    (hbal : ∀ S : Finset (Fin n), S.card < t → coef g S = 0) (U : Finset (Fin n))
    (hU : (univ \ U).card < t) :
    ∑ V ∈ U.powerset, sg (g (ind V)) = 0 := by
  set T := univ \ U with hT
  have h1 : ∀ x : Fin n → Bool, ∏ i ∈ T, (1 + sg (x i))
      = if (∀ i ∈ T, x i = false) then (2:ℤ) ^ T.card else 0 := by
    intro x
    split_ifs with h
    · rw [Finset.prod_congr rfl (fun i hi => show 1 + sg (x i) = 2 by rw [h i hi]; rfl)]; simp
    · push Not at h
      obtain ⟨i, hi, hx⟩ := h
      apply Finset.prod_eq_zero hi
      simp at hx; simp [sg, hx]
  have h2 : ∀ x : Fin n → Bool, ∏ i ∈ T, (1 + sg (x i))
      = ∑ S ∈ T.powerset, chi S x := by
    intro x
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl (fun S _ => by rw [chi_eq]; rfl)
  have h3 : ∑ x : Fin n → Bool, sg (g x) * ∏ i ∈ T, (1 + sg (x i)) = 0 := by
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun S hS => ?_)
    have := hbal S (lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hS)) hU)
    rw [← this, coef]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  simp_rw [h1, mul_ite, mul_zero] at h3
  rw [← Finset.sum_filter, ← Finset.sum_mul] at h3
  have h4 : ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∀ i ∈ T, x i = false), sg (g x) = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (by positivity)
  rw [← h4]
  symm
  apply Finset.sum_nbij' supp ind
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_powerset]
    intro i hi
    by_contra hiU
    have := hx i (by simp [hT, hiU])
    simp [supp] at hi; rw [hi] at this; exact absurd this (by simp)
  · intro V hV
    rw [Finset.mem_powerset] at hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have : i ∉ V := fun h => by simp [hT] at hi; exact hi (hV h)
    simp [ind, this]
  · intro x _; exact supp_ind (supp x) ▸ by simp [ind_supp]
  · intro V _; exact supp_ind V
  · intro x _; rw [ind_supp]

/-- `#{V ⊆ U : g(1_V)} · 2 = 2^|U|` on a balanced subcube. -/
theorem count_half {t : ℕ} (g : (Fin n → Bool) → Bool)
    (hbal : ∀ S : Finset (Fin n), S.card < t → coef g S = 0) (U : Finset (Fin n))
    (hU : (univ \ U).card < t) :
    2 * (U.powerset.filter (fun V => g (ind V) = true)).card = 2 ^ U.card := by
  have h := subcube_balanced g hbal U hU
  unfold sg at h
  rw [Finset.sum_ite] at h
  simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one] at h
  have hc : (U.powerset.filter (fun V => g (ind V) = true)).card
      + (U.powerset.filter (fun V => ¬ g (ind V) = true)).card = 2 ^ U.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have : ((U.powerset.filter (fun V => ¬ g (ind V) = true)).card : ℤ)
      = (U.powerset.filter (fun V => g (ind V) = true)).card := by linarith
  have h' := congrArg (fun z : ℤ => z) this
  omega

/-- the parity case -/
theorem parity_case (g : (Fin n → Bool) → Bool)
    (hbal : ∀ S : Finset (Fin n), S.card < n → coef g S = 0) :
    g = (fun x => decide (Odd (univ.filter (fun i => x i = true)).card)) ∨
    g = (fun x => !decide (Odd (univ.filter (fun i => x i = true)).card)) := by
  have hinv : ∀ x, (2:ℤ) ^ n * sg (g x) = coef g univ * chi univ x := by
    intro x
    rw [← inversion g x, Fintype.sum_eq_single (univ : Finset (Fin n))
      (fun S hS => by rw [hbal S (by simpa using (Finset.card_lt_iff_ne_univ S).mpr hS), zero_mul])]
  have hchi : ∀ x : Fin n → Bool,
      chi univ x = sg (decide (Odd (univ.filter (fun i => x i = true)).card)) := by
    intro x
    rw [chi_eq, Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    rcases Nat.even_or_odd (univ.filter (fun i => x i = true)).card with h | h
    · rw [h.neg_one_pow]
      have : ¬ Odd (univ.filter (fun i => x i = true)).card := Nat.not_odd_iff_even.mpr h
      simp [sg, this]
    · rw [h.neg_one_pow]; simp [sg, h]
  set x0 : Fin n → Bool := fun _ => false
  have hc0 : coef g univ = (2:ℤ) ^ n * sg (g x0) := by
    rw [hinv x0, chi]; simp [x0]
  have key : ∀ x, sg (g x) = sg (g x0) * sg (decide (Odd (univ.filter (fun i => x i = true)).card)) := by
    intro x
    have := hinv x
    rw [hc0, hchi x, mul_assoc] at this
    exact mul_left_cancel₀ (by positivity) this
  cases h0 : g x0
  · left; funext x; apply sg_inj; rw [key x, h0, show sg false = 1 from rfl, one_mul]
  · right; funext x; apply sg_inj; rw [key x, h0]
    cases decide (Odd (univ.filter (fun i => x i = true)).card) <;> simp [sg]

/-- GF(2) Möbius coefficient of `x_U`. -/
def mob (g : (Fin n → Bool) → Bool) (U : Finset (Fin n)) : ZMod 2 :=
  ∑ V ∈ U.powerset, if g (ind V) then 1 else 0

theorem mobius (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∑ U : Finset (Fin n), (if U ⊆ supp x then mob g U else 0) = if g x then 1 else 0 := by
  set B := supp x
  have e1 : ∀ U : Finset (Fin n), (if U ⊆ B then mob g U else 0)
      = ∑ V : Finset (Fin n), if V ⊆ U ∧ U ⊆ B then (if g (ind V) then (1 : ZMod 2) else 0) else 0 := by
    intro U
    unfold mob
    split_ifs with hUB
    · conv_rhs => rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext V; simp [hUB]) (fun _ _ => rfl)
    · exact (Finset.sum_eq_zero (fun V _ => if_neg (fun h => hUB h.2))).symm
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ V : Finset (Fin n),
      ∑ U : Finset (Fin n), (if V ⊆ U ∧ U ⊆ B then (if g (ind V) then (1 : ZMod 2) else 0) else 0)
      = (if g (ind V) then 1 else 0) * ((Finset.Icc V B).card : ZMod 2) := by
    intro V
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [show univ.filter (fun U => V ⊆ U ∧ U ⊆ B) = Finset.Icc V B from by
      ext U; simp [Finset.mem_Icc]]
  simp_rw [e2]
  rw [Fintype.sum_eq_single B]
  · simp [B, ind_supp]
  · intro V hV
    by_cases hVB : V ⊆ B
    · rw [Finset.card_Icc_finset hVB]
      have hlt : V.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVB, hV⟩)
      obtain ⟨k, hk⟩ : ∃ k, B.card - V.card = k + 1 := ⟨B.card - V.card - 1, by omega⟩
      rw [hk, pow_succ]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, mul_zero, mul_zero]
    · rw [show Finset.Icc V B = ∅ from by
          ext U; simp [Finset.mem_Icc]; intro h1 h2; exact hVB (h1.trans h2)]
      simp

theorem mob_zero {t : ℕ} (g : (Fin n → Bool) → Bool)
    (hpar : g ≠ fun x => decide (Odd (univ.filter (fun i => x i = true)).card))
    (hnpar : g ≠ fun x => !decide (Odd (univ.filter (fun i => x i = true)).card))
    (hbal : ∀ S : Finset (Fin n), S.card < t → coef g S = 0) (U : Finset (Fin n))
    (hU : n - t < U.card) : mob g U = 0 := by
  have hUn : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hcomp : (univ \ U).card < t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  by_cases h2 : 2 ≤ U.card
  · have hc := count_half g hbal U hcomp
    unfold mob
    rw [Finset.sum_boole]
    obtain ⟨k, hk⟩ : ∃ k, U.card = k + 2 := ⟨U.card - 2, by omega⟩
    rw [hk, pow_succ] at hc
    have hc2 : (U.powerset.filter (fun V => g (ind V) = true)).card = 2 * 2 ^ k := by omega
    rw [hc2]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · exfalso
    have htn : n ≤ t := by omega
    rcases parity_case g (fun S hS => hbal S (lt_of_lt_of_le hS htn)) with h | h
    · exact hpar h
    · exact hnpar h

/-- MOS Theorem 12. -/
theorem thm12 {t : ℕ} (g : (Fin n → Bool) → Bool)
    (hpar : g ≠ fun x => decide (Odd (univ.filter (fun i => x i = true)).card))
    (hnpar : g ≠ fun x => !decide (Odd (univ.filter (fun i => x i = true)).card))
    (hbal : ∀ S : Finset (Fin n), S.card < t → coef g S = 0) :
    ∃ p : MvPolynomial (Fin n) (ZMod 2), p.totalDegree ≤ n - t ∧
      ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ZMod 2) else 0) p = if g x then 1 else 0 := by
  refine ⟨∑ U ∈ univ.filter (fun U : Finset (Fin n) => U.card ≤ n - t),
      MvPolynomial.C (mob g U) * ∏ i ∈ U, MvPolynomial.X i, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun U hU => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    rw [Finset.sum_congr rfl (fun i _ => MvPolynomial.totalDegree_X (R := ZMod 2) i)]
    simpa using hU
  · intro x
    rw [← mobius g x, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
    simp only [MvPolynomial.eval_X]
    rw [Finset.prod_boole]
    have hsub : (∀ i ∈ U, x i = true) ↔ U ⊆ supp x := by
      constructor
      · intro h i hi; simp [supp, h i hi]
      · intro h i hi; simpa [supp] using h hi
    split_ifs with h1 h2 h2 <;> simp_all
    exact (mob_zero g hpar hnpar hbal U (by omega)).symm

end MOSJ

theorem MOSJ.coef_eq {n : ℕ} (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    MOSJ.coef g S = ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) := by
  unfold MOSJ.coef; exact Finset.sum_congr rfl (fun x _ => by rw [MOSJ.chi_eq]; rfl)

theorem solution {n t : ℕ} (g : (Fin n → Bool) → Bool)
    (hpar : g ≠ fun x => decide (Odd (Finset.univ.filter (fun i => x i = true)).card))
    (hnpar : g ≠ fun x => !decide (Odd (Finset.univ.filter (fun i => x i = true)).card))
    (hbal : ∀ S : Finset (Fin n), S.card < t →
      ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) = 0) :
    ∃ p : MvPolynomial (Fin n) (ZMod 2), p.totalDegree ≤ n - t ∧
      ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ZMod 2) else 0) p = if g x then 1 else 0 :=
  MOSJ.thm12 g hpar hnpar (fun S hS => (MOSJ.coef_eq g S).trans (hbal S hS))
