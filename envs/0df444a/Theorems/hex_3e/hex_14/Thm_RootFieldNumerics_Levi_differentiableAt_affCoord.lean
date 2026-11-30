-- Prove2me | Theorems.hex_3e.hex_14.Thm_RootFieldNumerics_Levi_differentiableAt_affCoord
-- name    : RootFieldNumerics.Levi.differentiableAt_affCoord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:59:50.757747+00:00
-- url     : https://prove2.me/theorems/3e146d6a-051c-5642-b026-5a49f6bea590
-- title:
--   Levi: differentiable At aff Coord
-- statement:
--   The Levi construction uses the differentiable At aff Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DifferentiableAtAffCoord.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DifferentiableAtAffCoord.lean#L79-L86

import Mathlib
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_10.hex_1e.Def_Development_WeilBound_CoreStatements_FlagImmersions_DifferentiableAtAffCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Heights₂.Heights.LowerBoundFree (torusSmul)
open ReciprocityTheory.AnForm
open RootFieldNumerics RootFieldNumerics.Levi
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem RootFieldNumerics.Levi.differentiableAt_affCoord (p : (k : K) → J k) (z : (Σ k, J k) → ℂ) (hp : ∀ k, z ⟨k, p k⟩ ≠ 0) :
    DifferentiableAt ℂ (affCoord p) z := by sorry
