-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:19:21.266838+00:00
-- url     : https://prove2.me/submissions/9fe0edec-f14c-463d-8b4e-f9d143ba88b4

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) : eps5 y = 0 := by
  unfold eps5
  exact dite_eq_right_iff.mpr fun hb => (hy hb.1).elim

lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  eps5_of_not_injective fun hinj => hab (hinj hy)

lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y := by
  unfold eps5
  by_cases h : Function.Bijective y
  · have hσ : Function.Bijective (y ∘ σ) := h.comp σ.bijective
    simp only [hσ, h, ↓reduceDIte]
    have heq : Equiv.ofBijective (y ∘ σ) hσ = (Equiv.ofBijective y h) * σ := by
      ext i; rfl
    rw [heq, map_mul, Units.val_mul, mul_comm]
  · have hσ : ¬ Function.Bijective (y ∘ σ) := fun hb => by
      have : Function.Bijective ((y ∘ σ) ∘ σ.symm) := hb.comp σ.symm.bijective
      have heq : (y ∘ σ) ∘ σ.symm = y := by funext i; simp
      rw [heq] at this
      exact h this
    simp only [hσ, h, ↓reduceDIte, mul_zero]

lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y := by
  rw [eps5_comp_perm, Equiv.Perm.sign_swap hab]
  simp

/-- Adjacent-transposition cycle `swap a (a+1) * ... * swap (a+k-1) (a+k)` on `Fin 5`. -/
private def cycleUp (a : ℕ) : ∀ (k : ℕ), a + k < 5 → Equiv.Perm (Fin 5)
  | 0, _ => 1
  | k + 1, hk => cycleUp a k (by omega) * Equiv.swap ⟨a + k, by omega⟩ ⟨a + k + 1, hk⟩

private lemma sign_cycleUp (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5),
    (Equiv.Perm.sign (cycleUp a k hk) : ℤ) = (-1 : ℤ) ^ k
  | 0, _ => by simp [cycleUp]
  | k + 1, hk => by
    have hne : (⟨a + k, by omega⟩ : Fin 5) ≠ ⟨a + k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [cycleUp, map_mul, Units.val_mul, sign_cycleUp a k (by omega),
      Equiv.Perm.sign_swap hne]
    simp [pow_succ]

private lemma cycleUp_apply (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5) (j : Fin 5),
    (cycleUp a k hk j).1 =
      if j.1 < a then j.1
      else if j.1 < a + k then j.1 + 1
      else if j.1 = a + k then a
      else j.1
  | 0, _, j => by
    simp only [cycleUp, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | k + 1, hk, j => by
    rw [cycleUp, Equiv.Perm.mul_apply, cycleUp_apply a k (by omega)]
    have hj : (Equiv.swap (⟨a + k, by omega⟩ : Fin 5) ⟨a + k + 1, hk⟩ j).1 =
        if j.1 = a + k then a + k + 1 else if j.1 = a + k + 1 then a + k else j.1 := by
      by_cases h1 : j = ⟨a + k, by omega⟩
      · subst h1; simp
      · by_cases h2 : j = ⟨a + k + 1, hk⟩
        · subst h2; simp
        · have hv1 : j.1 ≠ a + k := fun h => h1 (Fin.ext h)
          have hv2 : j.1 ≠ a + k + 1 := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [hv1, hv2]
    rw [hj]
    split_ifs <;> omega

/-- **Six-Index Plücker Identity on `Fin 5`:** for any `a : Fin 6 → Fin 5` and any
vector `u : Fin 5 → A`, the alternating sum `∑ k : Fin 6, (-1)^k • (u (a k) * eps5 (a ∘ k.succAbove))`
vanishes identically! -/
theorem eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 := by
  have hcard : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨x₀, y₀, hne₀, hxy₀⟩ := Fintype.exists_ne_map_eq_of_card_lt a hcard
  have ⟨x, y, hlt, hxy⟩ : ∃ x y : Fin 6, x < y ∧ a x = a y := by
    rcases lt_or_gt_of_ne hne₀ with h | h
    · exact ⟨x₀, y₀, h, hxy₀⟩
    · exact ⟨y₀, x₀, h, hxy₀.symm⟩
  have hzero : ∀ k : Fin 6, k ≠ x → k ≠ y → eps5 (a ∘ k.succAbove) = 0 := by
    intro k hkx hky
    obtain ⟨ix, hix⟩ : ∃ i : Fin 5, k.succAbove i = x := by
      have : x ∈ Set.range k.succAbove := by rw [Fin.range_succAbove]; exact hkx.symm
      exact this
    obtain ⟨iy, hiy⟩ : ∃ i : Fin 5, k.succAbove i = y := by
      have : y ∈ Set.range k.succAbove := by rw [Fin.range_succAbove]; exact hky.symm
      exact this
    have hi_ne : ix ≠ iy := fun h => ne_of_lt hlt (by rw [← hix, ← hiy, h])
    exact eps5_eq_zero_of_eq hi_ne (by simp [Function.comp_apply, hix, hiy, hxy])
  have hpair : ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) =
      (-1 : ℤ) ^ (x : ℕ) • (u (a x) * (eps5 (a ∘ x.succAbove) : A)) +
      (-1 : ℤ) ^ (y : ℕ) • (u (a y) * (eps5 (a ∘ y.succAbove) : A)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Fin 6)))]
    · rw [Finset.sum_pair (ne_of_lt hlt)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hzero k hk.1 hk.2, Int.cast_zero, mul_zero, smul_zero]
  rw [hpair, ← hxy]
  let d : ℕ := y.1 - 1 - x.1
  have hxd : x.1 + d < 5 := by omega
  let σ : Equiv.Perm (Fin 5) := cycleUp x.1 d hxd
  have hcomp : a ∘ x.succAbove = (a ∘ y.succAbove) ∘ σ := by
    funext j
    simp only [Function.comp_apply]
    have hσ := cycleUp_apply x.1 d hxd j
    change a (x.succAbove j) = a (y.succAbove (σ j))
    by_cases h1 : j.1 < x.1
    · have hσj : (σ j).1 = j.1 := by dsimp only [σ]; rw [hσ]; simp [h1]
      have hx : (x.succAbove j).1 = j.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < x from h1)]; rfl
      have hy : (y.succAbove (σ j)).1 = j.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
          change (σ j).1 < y.1; omega)]
        exact hσj
      exact congrArg a (Fin.ext (hx.trans hy.symm))
    · by_cases h2 : j.1 < x.1 + d
      · have hσj : (σ j).1 = j.1 + 1 := by dsimp only [σ]; rw [hσ]; simp [h1, h2]
        have hx : (x.succAbove j).1 = j.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
            change x.1 ≤ j.1; omega)]; rfl
        have hy : (y.succAbove (σ j)).1 = j.1 + 1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
            change (σ j).1 < y.1; omega)]
          exact hσj
        exact congrArg a (Fin.ext (hx.trans hy.symm))
      · by_cases h3 : j.1 = x.1 + d
        · have hσj : (σ j).1 = x.1 := by dsimp only [σ]; rw [hσ]; simp [h3]
          have hx : x.succAbove j = y := Fin.ext (by
            rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
              change x.1 ≤ j.1; omega)]
            change j.1 + 1 = y.1; omega)
          have hy : y.succAbove (σ j) = x := Fin.ext (by
            rw [Fin.succAbove_of_castSucc_lt _ _ (show (σ j).castSucc < y by
              change (σ j).1 < y.1; omega)]
            exact hσj)
          rw [hx, hy, hxy]
        · have hσj : (σ j).1 = j.1 := by dsimp only [σ]; rw [hσ]; simp [h1, h2, h3]
          have hx : (x.succAbove j).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show x ≤ j.castSucc by
              change x.1 ≤ j.1; omega)]; rfl
          have hy : (y.succAbove (σ j)).1 = j.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (show y ≤ (σ j).castSucc by
              change y.1 ≤ (σ j).1; omega)]
            change (σ j).1 + 1 = j.1 + 1; omega
          exact congrArg a (Fin.ext (hx.trans hy.symm))
  rw [hcomp, eps5_comp_perm, sign_cycleUp x.1 d hxd, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hmul : u (a x) * ((-1 : A) ^ d * (eps5 (a ∘ y.succAbove) : A)) =
      (-1 : ℤ) ^ d • (u (a x) * (eps5 (a ∘ y.succAbove) : A)) := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  rw [hmul, ← mul_zsmul, ← pow_add, ← add_zsmul]
  have hpow : (-1 : ℤ) ^ (x.1 + d) + (-1 : ℤ) ^ y.1 = 0 := by
    have hy1 : y.1 = (x.1 + d) + 1 := by omega
    rw [hy1, pow_succ]; ring
  rw [hpow, zero_zsmul]

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

section Ext5AlgProof

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

lemma sumTriplesVal_smul (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω := by
  simp only [sumTriplesVal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [smul_smul]

lemma sumTriplesVal_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω := by
  simp only [sumTriplesVal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumQuadsVal_smul (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω := by
  simp only [sumQuadsVal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [smul_smul]

lemma sumQuadsVal_sub (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω := by
  simp only [sumQuadsVal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [sub_smul]

/-- Wedge of a 1-form `∑ u_s ι(ω_s)` with `sumPairsVal c ω`. -/
lemma oneForm_mul_sumPairsVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω := by
  unfold sumPairsVal
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s a b : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) =
      (if s < a ∧ a < b then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b))
        else 0) +
      (if a < s ∧ s < b then
          (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b))
        else 0) +
      (if a < b ∧ b < s then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s))
        else 0) := by
    intro s a b
    by_cases hab : a < b
    · rw [ite_eq_left_iff.mpr (fun h => (h hab).elim), Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc]
      rcases lt_trichotomy s a with hsa | rfl | has
      · have h0 : s < a ∧ a < b := ⟨hsa, hab⟩
        have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hsa h.1
        have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm (lt_trans hsa hab) h.2
        rw [ite_eq_left_iff.mpr (fun h => (h h0).elim),
          ite_eq_right_iff.mpr (fun h => (h1 h).elim),
          ite_eq_right_iff.mpr (fun h => (h2 h).elim), add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < b) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (s < b ∧ b < s) := fun h => lt_asymm hab h.2
        simp only [h0, h2, ↓reduceIte, add_zero, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
      · rcases lt_trichotomy s b with hsb | rfl | hbs
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : a < s ∧ s < b := ⟨has, hsb⟩
          have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm hsb h.2
          rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
            ite_eq_left_iff.mpr (fun h => (h h1).elim),
            ite_eq_right_iff.mpr (fun h => (h2 h).elim), zero_add, add_zero,
            ι_anticomm (ω s) (ω a), neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < a ∧ a < s) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < s) := fun h => lt_irrefl _ h.2
          simp only [h0, h1, ↓reduceIte, add_zero,
            ι_anticomm (ω s) (ω a), neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero,
            mul_zero, neg_zero, smul_zero]
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hbs h.2
          have h2 : a < b ∧ b < s := ⟨hab, hbs⟩
          rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
            ite_eq_right_iff.mpr (fun h => (h1 h).elim),
            ite_eq_left_iff.mpr (fun h => (h h2).elim), zero_add, zero_add,
            ι_anticomm (ω s) (ω a), neg_mul, mul_assoc, ι_anticomm (ω s) (ω b),
            mul_neg, neg_neg, ← mul_assoc]
    · have h0 : ¬ (s < a ∧ a < b) := fun h => hab h.2
      have h1 : ¬ (a < s ∧ s < b) := fun h => hab (lt_trans h.1 h.2)
      have h2 : ¬ (a < b ∧ b < s) := fun h => hab h.1
      rw [ite_eq_right_iff.mpr (fun h => (hab h).elim), mul_zero,
        ite_eq_right_iff.mpr (fun h => (h0 h).elim),
        ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        ite_eq_right_iff.mpr (fun h => (h2 h).elim), add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS2 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < s ∧ s < b then
          (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (-(u q * c p r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0 := Finset.sum_comm
  have hS3 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < b ∧ b < s then
          (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (u r * c p q) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hS2, hS3, sumTriplesVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- Wedge of a 1-form `∑ u_s ι(ω_s)` with `sumTriplesVal c ω`. -/
lemma oneForm_mul_sumTriplesVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun a b p q =>
        u a * c b p q - u b * c a p q + u p * c a b q - u q * c a b p) ω := by
  unfold sumTriplesVal
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s p q r : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if p < q ∧ q < r then
          c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
        else 0) =
      (if s < p ∧ p < q ∧ q < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω p) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < s ∧ s < q ∧ q < r then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω s) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < q ∧ q < s ∧ s < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω r)) else 0) +
      (if p < q ∧ q < r ∧ r < s then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω r) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s p q r
    by_cases hpqr : p < q ∧ q < r
    · rcases hpqr with ⟨hpq, hqr⟩
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpq, hqr⟩).elim), Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc]
      rcases lt_trichotomy s p with hsp | rfl | hps
      · have h0 : s < p ∧ p < q ∧ q < r := ⟨hsp, hpq, hqr⟩
        have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hsp h.1
        have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm (lt_trans hsp hpq) h.2.1
        have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h =>
          lt_asymm (lt_trans (lt_trans hsp hpq) hqr) h.2.2
        rw [if_pos h0, if_neg h1,
          if_neg h2, if_neg h3,
          add_zero, add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < q ∧ q < r) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (s < q ∧ q < s ∧ s < r) := fun h => lt_asymm hpq h.2.1
        have h3 : ¬ (s < q ∧ q < r ∧ r < s) := fun h => lt_asymm (lt_trans hpq hqr) h.2.2
        rw [if_neg h0, if_neg h0,
          if_neg h2, if_neg h3,
          add_zero, add_zero, add_zero,
          ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, smul_zero]
      · rcases lt_trichotomy s q with hsq | rfl | hqs
        · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
          have h1 : p < s ∧ s < q ∧ q < r := ⟨hps, hsq, hqr⟩
          have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm hsq h.2.1
          have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => lt_asymm (lt_trans hsq hqr) h.2.2
          rw [if_neg h0, if_pos h1,
            if_neg h2, if_neg h3,
            zero_add, add_zero, add_zero,
            ι_anticomm (ω s) (ω p), neg_mul, neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < p ∧ p < s ∧ s < r) := fun h => lt_asymm hps h.1
          have h1 : ¬ (p < s ∧ s < s ∧ s < r) := fun h => lt_irrefl _ h.2.1
          have h3 : ¬ (p < s ∧ s < r ∧ r < s) := fun h => lt_asymm hqr h.2.2
          rw [if_neg h0, if_neg h1,
            if_neg h1, if_neg h3,
            add_zero, add_zero, add_zero,
            ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
            ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero, zero_mul, smul_zero]
        · rcases lt_trichotomy s r with hsr | rfl | hrs
          · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hqs h.2.1
            have h2 : p < q ∧ q < s ∧ s < r := ⟨hpq, hqs, hsr⟩
            have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => lt_asymm hsr h.2.2
            rw [if_neg h0, if_neg h1,
              if_pos h2, if_neg h3,
              zero_add, zero_add, add_zero,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc]
          · have h0 : ¬ (s < p ∧ p < q ∧ q < s) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < s) := fun h => lt_asymm hqs h.2.1
            have h2 : ¬ (p < q ∧ q < s ∧ s < s) := fun h => lt_irrefl _ h.2.2
            rw [if_neg h0, if_neg h1,
              if_neg h2, if_neg h2,
              add_zero, add_zero, add_zero,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)),
              ExteriorAlgebra.ι_sq_zero, mul_zero, smul_zero]
          · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => lt_asymm hps h.1
            have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => lt_asymm hqs h.2.1
            have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => lt_asymm hrs h.2.2
            have h3 : p < q ∧ q < r ∧ r < s := ⟨hpq, hqr, hrs⟩
            rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
              ite_eq_right_iff.mpr (fun h => (h1 h).elim),
              ite_eq_right_iff.mpr (fun h => (h2 h).elim),
              ite_eq_left_iff.mpr (fun h => (h h3).elim),
              zero_add, zero_add, zero_add,
              ι_anticomm (ω s) (ω p), neg_mul, mul_assoc (ExteriorAlgebra.ι A (ω p)),
              ι_anticomm (ω s) (ω q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)),
              ι_anticomm (ω s) (ω r), mul_neg, ← mul_assoc, smul_neg, neg_smul]
    · have h0 : ¬ (s < p ∧ p < q ∧ q < r) := fun h => hpqr ⟨h.2.1, h.2.2⟩
      have h1 : ¬ (p < s ∧ s < q ∧ q < r) := fun h => hpqr ⟨lt_trans h.1 h.2.1, h.2.2⟩
      have h2 : ¬ (p < q ∧ q < s ∧ s < r) := fun h => hpqr ⟨h.1, lt_trans h.2.1 h.2.2⟩
      have h3 : ¬ (p < q ∧ q < r ∧ r < s) := fun h => hpqr ⟨h.1, h.2.1⟩
      rw [ite_eq_right_iff.mpr (fun h => (hpqr h).elim), mul_zero,
        ite_eq_right_iff.mpr (fun h => (h0 h).elim),
        ite_eq_right_iff.mpr (fun h => (h1 h).elim),
        ite_eq_right_iff.mpr (fun h => (h2 h).elim),
        ite_eq_right_iff.mpr (fun h => (h3 h).elim), add_zero, add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS2 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < s ∧ s < q ∧ q < r then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω s) *
            ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (-(u b * c a p q)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := Finset.sum_comm
  have hS3 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < s ∧ s < r then
          (u s * c p q r) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω r)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (u p * c a b q) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hS4 : (∑ s : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r ∧ r < s then
          (-(u s * c p q r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) *
            ExteriorAlgebra.ι A (ω r) * ExteriorAlgebra.ι A (ω s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
        if a < b ∧ b < p ∧ p < q then
          (-(u q * c a b p)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
            ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hS2, hS3, hS4, sumQuadsVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- **Core Identity 1 (`α ∧ Θ_{ij} = u_j Φ_i - u_i Φ_j`):**
For any horizontal 1-form `∑ u_s ι(ω_s)` (`∑ v_m u_m = 0`), wedging with `Θ_{ij}` yields
`u_j • Φ_i - u_i • Φ_j`! -/
theorem oneForm_mul_thetaFormVal {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j := by
  rw [thetaFormVal, oneForm_mul_sumPairsVal, phiFormVal, phiFormVal,
    sumTriplesVal_smul, sumTriplesVal_smul, sumTriplesVal_sub]
  congr 1; funext p q r
  have hpl : ∀ m : Fin 5,
      u m * (eps5 ![i, j, p, q, r] : A) - u i * (eps5 ![m, j, p, q, r] : A) +
      u j * (eps5 ![m, i, p, q, r] : A) - u p * (eps5 ![m, i, j, q, r] : A) +
      u q * (eps5 ![m, i, j, p, r] : A) - u r * (eps5 ![m, i, j, p, q] : A) = 0 := by
    intro m
    have h := eps5_plucker6 u ![m, i, j, p, q, r]
    rw [Fin.sum_univ_six] at h
    have h0 : ![m, i, j, p, q, r] ∘ (0 : Fin 6).succAbove = ![i, j, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h1 : ![m, i, j, p, q, r] ∘ (1 : Fin 6).succAbove = ![m, j, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h2 : ![m, i, j, p, q, r] ∘ (2 : Fin 6).succAbove = ![m, i, p, q, r] := by
      funext k; fin_cases k <;> rfl
    have h3 : ![m, i, j, p, q, r] ∘ (3 : Fin 6).succAbove = ![m, i, j, q, r] := by
      funext k; fin_cases k <;> rfl
    have h4 : ![m, i, j, p, q, r] ∘ (4 : Fin 6).succAbove = ![m, i, j, p, r] := by
      funext k; fin_cases k <;> rfl
    have h5 : ![m, i, j, p, q, r] ∘ (5 : Fin 6).succAbove = ![m, i, j, p, q] := by
      funext k; fin_cases k <;> rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 by rfl,
      show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h0, h1, h2, h3, h4, h5] at h
    simpa only [pow_zero, pow_one, one_zsmul, neg_smul, ← sub_eq_add_neg,
      show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      show ((-1 : ℤ) ^ 4) = 1 by decide, show ((-1 : ℤ) ^ 5) = -1 by decide] using h
  have hsum : ∑ m : Fin 5, v m * (
      u m * (eps5 ![i, j, p, q, r] : A) - u i * (eps5 ![m, j, p, q, r] : A) +
      u j * (eps5 ![m, i, p, q, r] : A) - u p * (eps5 ![m, i, j, q, r] : A) +
      u q * (eps5 ![m, i, j, p, r] : A) - u r * (eps5 ![m, i, j, p, q] : A)) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hpl m, mul_zero]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hterm0 : ∑ m : Fin 5, v m * (u m * (eps5 ![i, j, p, q, r] : A)) = 0 := by
    have : ∑ m : Fin 5, v m * (u m * (eps5 ![i, j, p, q, r] : A)) =
        (∑ m : Fin 5, v m * u m) * (eps5 ![i, j, p, q, r] : A) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [this, hvu, zero_mul]
  rw [hterm0, zero_sub] at hsum
  have hf : ∀ (c : A) (g : Fin 5 → A),
      ∑ m : Fin 5, v m * (c * g m) = c * ∑ m : Fin 5, v m * g m := fun c g => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  simp only [hf] at hsum
  linear_combination -hsum

/-- **Core Identity 2 (`G_i Φ_j = G_j Φ_i`):**
Immediate corollary of `oneForm_mul_thetaFormVal` for `u = G` when `∑ G_s ω_s = 0`. -/
theorem G_smul_phiFormVal_eq {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i := by
  have h1 := oneForm_mul_thetaFormVal (K := K) (ω := ω) hvG i j
  have hzero : (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) = 0 := by
    have : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = ExteriorAlgebra.ι A (∑ s : Fin 5, G s • ω s) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
    rw [this, hGω, map_zero]
  rw [hzero, zero_mul] at h1
  exact sub_eq_zero.mp h1.symm |>.symm

/-- **Core Identity 3 (`G_r • (α ∧ Θ_{ij}) = (G_i c_j - G_j c_i) • Φ_r`):** -/
theorem G_smul_oneForm_mul_thetaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r := by
  rw [oneForm_mul_thetaFormVal hvc i j, smul_sub, smul_smul, smul_smul, mul_comm (G r) (c j),
    mul_comm (G r) (c i), ← smul_smul, ← smul_smul,
    G_smul_phiFormVal_eq hvG hGω r i, G_smul_phiFormVal_eq hvG hGω r j,
    smul_smul, smul_smul, mul_comm (c j) (G i), mul_comm (c i) (G j), sub_smul]

/-- **Core Identity 4 (Exact Carlson–Griffiths Split):**
For `ω_{ij} = -(R g_i g_j) • Θ_{ij}` and any horizontal 1-form `α = ∑ c_s ι(ω_s)`:
`α * (-(R g_i g_j) • Θ_{ij}) = (R c_i g_i - R c_j g_j) • (g_r • Φ_r)`! -/
theorem oneForm_mul_omegaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) := by
  have h1 := G_smul_oneForm_mul_thetaFormVal (K := K) hvG hvc hGω i j r
  have h2 := congrArg (fun x => (-(R * gi * gj * gr)) • x) h1
  rw [smul_smul, smul_smul] at h2
  have hlhs : -(R * gi * gj * gr) * G r = -(R * gi * gj) := by
    linear_combination -(R * gi * gj) * hgr
  have hrhs : -(R * gi * gj * gr) * (G i * c j - G j * c i) =
      (R * c i * gi - R * c j * gj) * gr := by
    linear_combination -(R * c j * gj * gr) * hgi + (R * c i * gi * gr) * hgj
  rw [hlhs, hrhs, ← smul_smul] at h2
  rw [Algebra.mul_smul_comm]
  exact h2

/-- **Core Identity 5 (`(∑ u_s ι(ω_s)) * Φ_r = u_r • vol4_E - (v · u) • vol4_r`):** -/
theorem oneForm_mul_phiFormVal (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r := by
  rw [phiFormVal, oneForm_mul_sumTriplesVal, vol4EVal, vol4RVal,
    sumQuadsVal_smul, sumQuadsVal_smul, sumQuadsVal_sub]
  congr 1; funext a b c d
  have hpl : ∀ m : Fin 5,
      u m * (eps5 ![r, a, b, c, d] : A) - u r * (eps5 ![m, a, b, c, d] : A) +
      u a * (eps5 ![m, r, b, c, d] : A) - u b * (eps5 ![m, r, a, c, d] : A) +
      u c * (eps5 ![m, r, a, b, d] : A) - u d * (eps5 ![m, r, a, b, c] : A) = 0 := by
    intro m
    have h := eps5_plucker6 u ![m, r, a, b, c, d]
    rw [Fin.sum_univ_six] at h
    have h0 : ![m, r, a, b, c, d] ∘ (0 : Fin 6).succAbove = ![r, a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h1 : ![m, r, a, b, c, d] ∘ (1 : Fin 6).succAbove = ![m, a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h2 : ![m, r, a, b, c, d] ∘ (2 : Fin 6).succAbove = ![m, r, b, c, d] := by
      funext k; fin_cases k <;> rfl
    have h3 : ![m, r, a, b, c, d] ∘ (3 : Fin 6).succAbove = ![m, r, a, c, d] := by
      funext k; fin_cases k <;> rfl
    have h4 : ![m, r, a, b, c, d] ∘ (4 : Fin 6).succAbove = ![m, r, a, b, d] := by
      funext k; fin_cases k <;> rfl
    have h5 : ![m, r, a, b, c, d] ∘ (5 : Fin 6).succAbove = ![m, r, a, b, c] := by
      funext k; fin_cases k <;> rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 by rfl,
      show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h0, h1, h2, h3, h4, h5] at h
    simpa only [pow_zero, pow_one, one_zsmul, neg_smul, ← sub_eq_add_neg,
      show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      show ((-1 : ℤ) ^ 4) = 1 by decide, show ((-1 : ℤ) ^ 5) = -1 by decide] using h
  have hsum : ∑ m : Fin 5, v m * (
      u m * (eps5 ![r, a, b, c, d] : A) - u r * (eps5 ![m, a, b, c, d] : A) +
      u a * (eps5 ![m, r, b, c, d] : A) - u b * (eps5 ![m, r, a, c, d] : A) +
      u c * (eps5 ![m, r, a, b, d] : A) - u d * (eps5 ![m, r, a, b, c] : A)) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hpl m, mul_zero]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hf : ∀ (k : A) (g : Fin 5 → A),
      ∑ m : Fin 5, v m * (k * g m) = k * ∑ m : Fin 5, v m * g m := fun k g => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hf0 : ∑ m : Fin 5, v m * (u m * (eps5 ![r, a, b, c, d] : A)) =
      (∑ m : Fin 5, v m * u m) * (eps5 ![r, a, b, c, d] : A) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hf0] at hsum
  simp only [hf] at hsum
  linear_combination hsum

/-- On any chart where `G_r` is a unit, the 4-form `vol4_E` vanishes identically! -/
theorem vol4EVal_eq_zero_of_unit {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 := by
  have h1 := oneForm_mul_phiFormVal (K := K) v G ω r
  have hzero : (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) = 0 := by
    have : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = ExteriorAlgebra.ι A (∑ s : Fin 5, G s • ω s) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
    rw [this, hGω, map_zero]
  rw [hzero, zero_mul, hvG, zero_smul, sub_zero] at h1
  have h2 := congrArg (fun x => gr • x) h1.symm
  rw [smul_smul, hgr, one_smul, smul_zero] at h2
  exact h2

/-- **Top-Degree Algebraic Collapse I:** any horizontal 1-form wedged with `Φ_s` vanishes! -/
theorem oneForm_mul_phiFormVal_eq_zero {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 := by
  rw [oneForm_mul_phiFormVal, vol4EVal_eq_zero_of_unit hvG hGω r gr hgr, hvc,
    smul_zero, zero_smul, sub_zero]

/-- **Top-Degree Algebraic Collapse II:** any two horizontal 1-forms wedged with `Θ_{ij}` vanish! -/
theorem twoForm_mul_thetaFormVal_eq_zero {v G c₁ c₂ : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 := by
  rw [mul_assoc, oneForm_mul_thetaFormVal hvc₂ i j, mul_sub, Algebra.mul_smul_comm,
    Algebra.mul_smul_comm, oneForm_mul_phiFormVal_eq_zero hvG hvc₁ hGω r gr hgr i,
    oneForm_mul_phiFormVal_eq_zero hvG hvc₁ hGω r gr hgr j, smul_zero, smul_zero, sub_zero]

end Ext5AlgProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgExt5AlgBundle.{u, v} where
  eps5_of_not_injective := FptGysinBindAlg.eps5_of_not_injective
  eps5_eq_zero_of_eq := FptGysinBindAlg.eps5_eq_zero_of_eq
  eps5_comp_perm := FptGysinBindAlg.eps5_comp_perm
  eps5_swap := FptGysinBindAlg.eps5_swap
  eps5_plucker6 := FptGysinBindAlg.eps5_plucker6
  sumTriplesVal_smul := FptGysinBindAlg.sumTriplesVal_smul
  sumTriplesVal_sub := FptGysinBindAlg.sumTriplesVal_sub
  sumQuadsVal_smul := FptGysinBindAlg.sumQuadsVal_smul
  sumQuadsVal_sub := FptGysinBindAlg.sumQuadsVal_sub
  oneForm_mul_sumPairsVal := FptGysinBindAlg.oneForm_mul_sumPairsVal
  oneForm_mul_sumTriplesVal := FptGysinBindAlg.oneForm_mul_sumTriplesVal
  oneForm_mul_thetaFormVal := FptGysinBindAlg.oneForm_mul_thetaFormVal
  G_smul_phiFormVal_eq := FptGysinBindAlg.G_smul_phiFormVal_eq
  G_smul_oneForm_mul_thetaFormVal := FptGysinBindAlg.G_smul_oneForm_mul_thetaFormVal
  oneForm_mul_omegaFormVal := FptGysinBindAlg.oneForm_mul_omegaFormVal
  oneForm_mul_phiFormVal := FptGysinBindAlg.oneForm_mul_phiFormVal
  vol4EVal_eq_zero_of_unit := FptGysinBindAlg.vol4EVal_eq_zero_of_unit
  oneForm_mul_phiFormVal_eq_zero := FptGysinBindAlg.oneForm_mul_phiFormVal_eq_zero
  twoForm_mul_thetaFormVal_eq_zero := FptGysinBindAlg.twoForm_mul_thetaFormVal_eq_zero
