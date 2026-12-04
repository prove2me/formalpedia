-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.degFl_eq_flR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:44.437446+00:00
-- url     : https://prove2.me/submissions/cf721dff-c52a-4199-9f34-ca9a9b76d005

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_ce.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_coeff_negX
import Theorems.hex_b2.hex_4f.Thm_Formalism_DegreeFormula_PPowSum_degree_permExp
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
theorem _root_.solution (F : RP Ψ N) : degFl F = flR (negX F) := by
  rw [degFl, flR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hd : (permExp σ).degree = dimFl Ψ N := Formalism.DegreeFormula.PPowSum.degree_permExp σ
  rw [coeff_negX, hd]
  ring
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
