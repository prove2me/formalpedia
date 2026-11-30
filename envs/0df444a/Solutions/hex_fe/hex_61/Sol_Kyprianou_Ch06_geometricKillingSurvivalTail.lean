-- Prove2me | solution 1 for Kyprianou.Ch06.geometricKillingSurvivalTail
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T14:14:25.008151+00:00
-- url     : https://prove2.me/submissions/9e76f5df-75cc-4659-9c56-b60485a92ca2

import Mathlib
open MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rho : ℝ) (hr : 0 ≤ rho ∧ rho ≤ 1)
    (N : Ω → WithTop ℕ) (hN : Measurable N)
    (hMass : ∀ n : ℕ, P {w | N w = (n : WithTop ℕ)} =
      ENNReal.ofReal ((1-rho)*rho^n)) :
    ∀ n : ℕ, P {w | (n : WithTop ℕ) ≤ N w} = ENNReal.ofReal (rho^n) := by
  intro n
  have hfib : ∀ k : ℕ, MeasurableSet {w : Ω | N w = (k : WithTop ℕ)} :=
    fun k => hN (measurableSet_singleton _)
  have hlt : {w : Ω | N w < (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.range n, {w : Ω | N w = (k : WithTop ℕ)} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h
      have hne : N w ≠ ⊤ := lt_top_iff_ne_top.mp (lt_of_lt_of_le h le_top)
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      refine ⟨k, ?_, hk.symm⟩
      rw [← hk] at h
      exact WithTop.coe_lt_coe.mp h
    · rintro ⟨k, hk, hkw⟩
      rw [hkw]
      exact WithTop.coe_lt_coe.mpr hk
  have hmeas_lt : MeasurableSet {w : Ω | N w < (n : WithTop ℕ)} := by
    rw [hlt]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun k _ => hfib k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun k : ℕ => {w : Ω | N w = (k : WithTop ℕ)}) := by
    intro k _ l _ hkl
    change Disjoint {w : Ω | N w = (k : WithTop ℕ)} {w : Ω | N w = (l : WithTop ℕ)}
    rw [Set.disjoint_left]
    intro w hk hl
    simp only [Set.mem_setOf_eq] at hk hl
    exact hkl (WithTop.coe_injective (hk.symm.trans hl))
  have hPsum : P {w | N w < (n : WithTop ℕ)} =
      (Finset.sum (Finset.range n) (fun k => ENNReal.ofReal ((1-rho)*rho^k))) := by
    rw [hlt]
    rw [measure_biUnion_finset (s := Finset.range n)
      (f := fun k : ℕ => {w : Ω | N w = (k : WithTop ℕ)}) hdisj (fun k _ => hfib k)]
    exact Finset.sum_congr rfl fun k _ => hMass k
  have hfinlt : P {w | N w < (n : WithTop ℕ)} ≠ ⊤ := by
    rw [hPsum]
    exact ENNReal.sum_ne_top.mpr (fun k _ => ENNReal.ofReal_ne_top)
  have hcompl : {w : Ω | (n : WithTop ℕ) ≤ N w} =
      {w : Ω | N w < (n : WithTop ℕ)}ᶜ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
  have hge_fin : P {w | (n : WithTop ℕ) ≤ N w} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hge_fin]
  congr 1
  have hgeom : (Finset.sum (Finset.range n) (fun k => (1-rho)*rho^k)) = 1 - rho^n := by
    rw [← Finset.mul_sum]
    have h := geom_sum_mul rho n
    linarith [h]
  have htoRealSum : (Finset.sum (Finset.range n) (fun k => ENNReal.ofReal ((1-rho)*rho^k))).toReal =
      1 - rho^n := by
    rw [ENNReal.toReal_sum (fun k _ => ENNReal.ofReal_ne_top)]
    rw [Finset.sum_congr rfl (fun k _ => ENNReal.toReal_ofReal
      (mul_nonneg (by linarith [hr.2]) (pow_nonneg hr.1 k)))]
    exact hgeom
  calc (P {w | (n : WithTop ℕ) ≤ N w}).toReal
      = (P Set.univ - P {w | N w < (n : WithTop ℕ)}).toReal := by
        rw [hcompl, measure_compl hmeas_lt hfinlt]
    _ = (P Set.univ).toReal - (P {w | N w < (n : WithTop ℕ)}).toReal :=
        ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _)
    _ = 1 - (1 - rho^n) := by
        rw [measure_univ, hPsum, htoRealSum]
        norm_num
    _ = rho^n := by ring
