-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitNullSuperlevelCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:58:16.004802+00:00
-- url     : https://prove2.me/submissions/4da518f3-ed31-45ca-bb93-32b7bed48189

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_07.hex_e9.Thm_Kyprianou_Ch05_closedRandomNullSetSuperlevelV1
import Theorems.hex_bd.hex_bf.Thm_Kyprianou_Ch05_discountedHitPayoffHorizonBoundV1
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Apply the proved random closed-set superlevel result at a/2, using the finite-horizon discounted payoff estimate and exp(-T) ≤ a/2. Union the superlevel with its reflection to cover absolute high-payoff points by a closed null set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (A : Set (Ω × ℝ)) (hm : MeasurableSet A)
    (hc : ∀ ω, IsClosed (Prod.mk ω ⁻¹' A))
    (hn : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (hcover : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, (ω, X t ω) ∈ A)
    (a : ℝ) (ha : 0 < a) (hT : Real.exp (-(T : ℝ)) ≤ a / 2) :
    ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
      ∀ x : ℝ, ENNReal.ofReal a ≤
        (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
          if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) →
        |x| ∈ C := by
  let D := {x : ℝ | ENNReal.ofReal (a / 2) ≤ P ((fun ω => (ω, x)) ⁻¹' A)}
  have hdpos : 0 < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨hdc, hdz⟩ := Kyprianou.Ch05.closedRandomNullSetSuperlevelV1
    P A hm hc hn _ hdpos
  change IsClosed D at hdc
  change volume D = 0 at hdz
  let C := D ∪ (fun x : ℝ => -x) ⁻¹' D
  refine ⟨C, hdc.union (hdc.preimage continuous_neg), ?_, ?_⟩
  · have hneg : volume ((fun x : ℝ => -x) ⁻¹' D) = 0 := by
      rw [Measure.measure_preimage_neg, hdz]
    exact measure_union_null hdz hneg
  · intro x hx
    let B := (fun ω => (ω, x)) ⁻¹' A
    have hBm : MeasurableSet B := hm.preimage (measurable_id.prodMk measurable_const)
    have hB : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, X t ω = x → ω ∈ B := by
      filter_upwards [hcover] with ω hw t ht he
      change (ω, x) ∈ A
      rw [← he]
      exact hw t ht
    have hle := hx.trans (Kyprianou.Ch05.discountedHitPayoffHorizonBoundV1
      P X x T B hBm hB)
    have hD : x ∈ D := by
      change ENNReal.ofReal (a / 2) ≤ P B
      by_contra hlt
      have hlt' : P B < ENNReal.ofReal (a / 2) := lt_of_not_ge hlt
      have hh : P B + ENNReal.ofReal (Real.exp (-(T : ℝ))) <
          ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) :=
        (add_le_add (le_refl (P B)) (ENNReal.ofReal_le_ofReal hT)).trans_lt
          (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt')
      have he : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) =
          ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ a / 2) (by linarith)]
        congr 1
        ring
      exact (not_lt_of_ge hle) (hh.trans_eq he)
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0]
      exact Or.inl hD
    · rw [abs_of_neg (lt_of_not_ge hx0)]
      right
      simpa using hD

