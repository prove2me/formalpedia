-- Prove2me | Theorems.hex_35.hex_18.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_ptsIntegral_congr_g_718f15a65911
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_ptsIntegral_congr_g_718f15a65911
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:59.500481+00:00
-- url     : https://prove2.me/theorems/351878b5-400d-5a6d-8280-454b8f037d6b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step pts Integral congr g 718f15a65911: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step pts Integral congr g 718f15a65911
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step pts Integral congr g 718f15a65911 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Step pts Integral congr g 718f15a65911 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesStep.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesStep.lean#L31-L44

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesStep
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_ptsIntegral_congr_g_718f15a65911 (P : Ideal (MRing ι)) {e : ℕ} (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    {g g' : ((Σ k, ι k) → ℂ) → ℝ} (hg : ∀ z ∈ mcPts P, g z = g' z) :
    ptsIntegral P φ g = ptsIntegral P φ g' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesStep».«ptsIntegral_congr_g» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_ptsIntegral_congr_g_718f15a65911
