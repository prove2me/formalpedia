-- Prove2me | Theorems.hex_37.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_X_f068b66d2a31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_X_f068b66d2a31
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:08.479786+00:00
-- url     : https://prove2.me/theorems/37b27f4a-cbc9-5d29-9a45-7842b8847104
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Multi Homog X f068b66d2a31: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Multi Homog X f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Multi Homog X f068b66d2a31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt is Multi Homog X f068b66d2a31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L55-L65

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_X_f068b66d2a31 [DecidableEq K] (p : Σ k, ι k) : IsMultiHomog (X p : MRing ι) (Pi.single p.1 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionMixedAlt».«isMultiHomog_X» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_X_f068b66d2a31
