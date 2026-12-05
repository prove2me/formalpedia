-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.line_none_h
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:49:57.585615+00:00
-- url     : https://prove2.me/submissions/d02a2149-8375-4533-acbc-a957a017e21e

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_d3.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_full_2bef73e25aa8
import Theorems.hex_ff.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.RootNum
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable {M : RootModel Ψ N} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
theorem solution (R : RealTie M S n) (t : ℝ) (ht0 : 0 < t) (ht : t ≤ S.t₀) (z : (Σ k, M.ι k) → ℂ)
    (hz : z ∈ mcPts M.P) : (R.Re.line none t).h z = M.A.h z := by
  obtain ⟨x, c, hc, hzx⟩ := GroundTheory.Heights₂.Heights.Targets.ResAboveCover.surj_all
    GroundTheory.Heights₂.Heights.HilbertSamuel.NonvanishingDense.full M.P R.Re.J R.Re.R R.Re.arith z hz
  have hum : R.Re.R.lift x x ∈ mcPts M.P := R.Re.R.mem x x (R.Re.R.mem_U x)
  have e := R.Re.line_eq none t ht0 ht x
  rw [R.phT_none, add_zero] at e
  have e' : (R.Re.line none t).h (R.Re.R.lift x x) = (R.Re.ref none).h (R.Re.R.lift x x) :=
    Real.log_injOn_pos (Set.mem_Ioi.2 ((R.Re.line none t).pos _ hum.1))
      (Set.mem_Ioi.2 ((R.Re.ref none).pos _ hum.1)) e
  rw [← R.ref_none.2 z hz, hzx, (R.Re.line none t).smul c _ hc, (R.Re.ref none).smul c _ hc, e',
    R.Re.line_deg]
