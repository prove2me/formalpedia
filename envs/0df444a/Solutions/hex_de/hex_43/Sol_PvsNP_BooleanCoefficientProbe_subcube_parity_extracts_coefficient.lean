-- Prove2me | solution 1 for PvsNP.BooleanCoefficientProbe.subcube_parity_extracts_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T17:07:05.408374+00:00
-- url     : https://prove2.me/submissions/362c9117-cfa3-4637-8410-564504651a2f

import Mathlib

set_option autoImplicit false

namespace BooleanCoefficientProbeProof

variable {Index : Type} [DecidableEq Index]

/-- Evaluation of a squarefree Boolean monomial on an indicator assignment. -/
private def bit (vars point : Finset Index) : ZMod 2 :=
  if vars ⊆ point then 1 else 0

/-- Parity over the Boolean subcube supported by the probe selects the
same monomial and annihilates all others. -/
theorem monomial_probe (vars probe : Finset Index) :
    (∑ point ∈ probe.powerset, bit vars point) = if vars = probe then 1 else 0 := by
  classical
  unfold bit
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.Icc_eq_filter_powerset]
  by_cases subset : vars ⊆ probe
  · rw [Finset.card_Icc_finset subset]
    by_cases same : vars = probe
    · subst vars
      simp
    · have strict : vars.card < probe.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset, same⟩)
      have degree : 0 < probe.card - vars.card := Nat.sub_pos_of_lt strict
      simp only [if_neg same, Nat.cast_pow]
      rw [ZMod.natCast_self 2, zero_pow degree.ne']
  · have unequal : vars ≠ probe := fun eq => subset (eq ▸ Finset.Subset.rfl)
    have absent : Finset.Icc vars probe = ∅ := by
      ext point
      constructor
      · intro member
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp member
        exact False.elim (subset (lo.trans hi))
      · intro member
        simp at member
    rw [absent, Finset.card_empty, Nat.cast_zero, if_neg unequal]

/-- Coefficient extraction from evaluations on all subsets of the monomial
probe. Missing terms of a sparse expansion have coefficient zero. -/
theorem extract_coefficient (support : Finset (Finset Index))
    (coeff : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ point ∈ probe.powerset, ∑ vars ∈ support, coeff vars * bit vars point) =
      if probe ∈ support then coeff probe else 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, monomial_probe, mul_ite, mul_one, mul_zero]
  simp

/-- In characteristic two the Boolean prefix-subset summation is its own
inverse. Thus the same parity formula reconstructs evaluation values from
the multilinear coefficient table and extracts that table from values. -/
theorem subset_sum_involution (f : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ middle ∈ probe.powerset, ∑ point ∈ middle.powerset, f point) = f probe := by
  classical
  have extend (middle : Finset Index) (inside : middle ∈ probe.powerset) :
      (∑ point ∈ middle.powerset, f point) =
        ∑ point ∈ probe.powerset, f point * bit point middle := by
    unfold bit
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext point
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun sub => ⟨sub.trans (Finset.mem_powerset.mp inside), sub⟩, And.right⟩
  rw [Finset.sum_congr rfl extend]
  simpa only [Finset.mem_powerset_self, if_pos] using
    extract_coefficient (probe.powerset) f probe

end BooleanCoefficientProbeProof


theorem solution {Index : Type} [DecidableEq Index]
    (support : Finset (Finset Index)) (coeff : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ point ∈ probe.powerset, ∑ vars ∈ support,
      coeff vars * (if vars ⊆ point then 1 else 0)) =
      if probe ∈ support then coeff probe else 0 :=
  BooleanCoefficientProbeProof.extract_coefficient support coeff probe
