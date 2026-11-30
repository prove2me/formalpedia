-- Prove2me | Theorems.hex_2d.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_mul_2a357406cb19
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_mul_2a357406cb19
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:00.971971+00:00
-- url     : https://prove2.me/theorems/2d6c6f55-0c7f-5a83-a568-88db55ee462f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along mul 2a357406cb19: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along mul 2a357406cb19
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along mul 2a357406cb19 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along mul 2a357406cb19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L21-L29

import Mathlib
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuRegSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_mul_2a357406cb19 {S : Set ((Σ k, ι k) → ℂ)} {f g : ((Σ k, ι k) → ℂ) → ℝ} (hf : SmoothAlong S f)
    (hg : SmoothAlong S g) : SmoothAlong S fun z => f z * g z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuRegSmooth».«smoothAlong_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_mul_2a357406cb19
