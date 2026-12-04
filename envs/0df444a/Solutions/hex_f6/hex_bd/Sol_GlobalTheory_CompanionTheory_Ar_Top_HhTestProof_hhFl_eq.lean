-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhFl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:39.358821+00:00
-- url     : https://prove2.me/submissions/29702b02-8ce7-4288-854d-4d8714980c9c

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_c0.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_negX_monomial
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hR_monomial
import Theorems.hex_4a.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhFl_monomial
import Theorems.hex_2e.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_monomial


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
theorem _root_.solution (II : IntersectionSystem) (F : RP Ψ N) : hhFl Ψ N II F = hR Ψ N II (negX F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => rw [negX_monomial, hhFl_monomial, hR_monomial]; ring
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
