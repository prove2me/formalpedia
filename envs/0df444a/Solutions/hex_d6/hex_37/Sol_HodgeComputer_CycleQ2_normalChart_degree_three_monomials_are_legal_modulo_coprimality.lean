-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_degree_three_monomials_are_legal_modulo_coprimality
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T20:13:08.239448+00:00
-- url     : https://prove2.me/submissions/ec0daee6-d31b-409e-826c-4931d1d235fe

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial


/-!
# The ten stratum monomials are legal denominators, up to coprimality

The parent asks for a denominator `S` with `S ≠ 0`, `S.IsHomogeneous 3`,
`S.totalDegree = 3`, `IsRelPrime F S` and `IsCharacter 0 S`.  This file proves that
each of the ten degree-three sixth-root-character-zero monomials

  X0^3,  X0^2 X4,  X0 X1 X3,  X0 X3 X5,  X0 X4^2,  X1 X3 X4,  X2^3,  X2 X3^2,
  X3 X4 X5,  X4^3

satisfies every one of those conditions **except the coprimality**: the monomial is
nonzero, homogeneous of degree 3, of total degree 3, and of sixth-root character 0.

The character computation uses the sixth-root weights `w = (2,1,0,3,2,1)`: the weight of
a monomial `X^d` is `∑_i w_i d_i`, and the ten monomials above have weight 0 or 6,
hence character 0.
-/

/-- The sixth-root character of the monomial with exponent vector `d`. -/
def monCharacter (v : Fin 6 →₀ ℕ) : ZMod 6 :=
  (Finsupp.weight (R := ℕ) sixthRootWeight v : ZMod 6)

lemma isCharacter_iff {χ : ZMod 6} {φ : AmbientPoly 5} :
    IsCharacter χ φ ↔ ∀ ⦃v : Fin 6 →₀ ℕ⦄, coeff v φ ≠ 0 → monCharacter v = χ := Iff.rfl

lemma monCharacter_add (d e : Fin 6 →₀ ℕ) :
    monCharacter (d + e) = monCharacter d + monCharacter e := by
  have h : Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight (d + e)
      = Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight d
        + Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight e :=
    (Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight).map_add d e
  simp only [monCharacter]
  rw [h, Nat.cast_add]

lemma monCharacter_single (i : Fin 6) (a : ℕ) :
    monCharacter (Finsupp.single i a) = (a : ZMod 6) * (sixthRootWeight i : ZMod 6) := by
  have h := Finsupp.weight_single (M := ℕ) (R := ℕ) sixthRootWeight i a
  simp only [monCharacter] at h ⊢
  rw [h]
  simp

/-- Every degree-three sixth-root-character-zero monomial is a legal denominator, up to
the coprimality condition. -/
theorem solution :
    ∀ (v : Fin 6 →₀ ℕ),
      (v = Finsupp.single 0 3 ∨
        v = Finsupp.single 0 2 + Finsupp.single 4 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 0 1 + Finsupp.single 4 2 ∨
        v = Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1 ∨
        v = Finsupp.single 2 3 ∨
        v = Finsupp.single 2 1 + Finsupp.single 3 2 ∨
        v = Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 ∨
        v = Finsupp.single 4 3) →
      ((MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 ∧
        (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 ∧
        (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 ∧
        IsCharacter 0 (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5)) := by
  intro v hv
  rcases hv with h | h | h | h | h | h | h | h | h | h
  · -- X0 3
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X0 2 X4 1
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X0 1 X1 1 X3 1
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X0 1 X3 1 X5 1
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X0 1 X4 2
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X1 1 X3 1 X4 1
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X2 3
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X2 1 X3 2
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X3 1 X4 1 X5 1
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply, Fin.sum_univ_succ, Finsupp.add_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_add, monCharacter_add, monCharacter_single, monCharacter_single, monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm
  · -- X4 3
    have hdeg : v.degree = 3 := by
      rw [h]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
    have hne : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p : AmbientPoly 5 => coeff v p) hz
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hh
      simp at hh
    have hh : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial 1 hdeg
    have htd : (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).totalDegree = 3 :=
      hh.totalDegree hne
    have hm : monCharacter v = 0 := by
      rw [h]
      rw [monCharacter_single]
      decide
    refine ⟨hne, hh, htd, ?_⟩
    rw [isCharacter_iff]
    intro e he
    have hmem : e ∈ (MvPolynomial.monomial v (1 : ℂ) : AmbientPoly 5).support :=
      MvPolynomial.mem_support_iff.mpr he
    have hed : e = v := by
      rw [MvPolynomial.support_monomial, if_neg (by norm_num)] at hmem
      exact Finset.mem_singleton.mp hmem
    rw [hed]
    exact hm


#print axioms solution
