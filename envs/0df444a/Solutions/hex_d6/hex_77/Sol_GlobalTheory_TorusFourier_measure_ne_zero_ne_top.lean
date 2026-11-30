-- Prove2me | solution 1 for GlobalTheory.TorusFourier.measure_ne_zero_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:05.234127+00:00
-- url     : https://prove2.me/submissions/4f2cc068-3abc-47e4-9a99-2be33fd1f97c

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup
import Theorems.hex_14.hex_b4.Thm_GlobalTheory_TorusFourier_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) : μ D ≠ 0 ∧ μ D ≠ ⊤ := by
  obtain ⟨n, ω, rfl⟩ := exists_basis L
  haveI := countable_toAddSubgroup (Submodule.span ℤ (Set.range ω))
  have h : μ D = μ (ZSpan.fundamentalDomain ω) :=
    IsAddFundamentalDomain.measure_eq (G := (Submodule.span ℤ (Set.range ω)).toAddSubgroup) hD
      (ZSpan.isAddFundamentalDomain' ω μ)
  rw [h]
  exact ⟨ZSpan.measure_fundamentalDomain_ne_zero ω,
    (ZSpan.fundamentalDomain_isBounded ω).measure_lt_top.ne⟩
end GlobalTheory.TorusFourier
