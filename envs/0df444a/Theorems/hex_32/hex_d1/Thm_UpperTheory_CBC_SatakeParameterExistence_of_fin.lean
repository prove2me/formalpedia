-- Prove2me | Theorems.hex_32.hex_d1.Thm_UpperTheory_CBC_SatakeParameterExistence_of_fin
-- name    : UpperTheory.CBC.SatakeParameterExistence.of_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:42:12.723775+00:00
-- url     : https://prove2.me/theorems/32d12cde-4874-5a16-9c12-e942e6dbe07a
-- title:
--   Satake Parameter Existence: of fin
-- statement:
--   The Satake Parameter Existence construction uses the of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/P_SSatEx.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/P_SSatEx.lean#L19-L23

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_89.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatLocFree
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_23.hex_02.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_P_SSatEx
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeParameterExistence

theorem UpperTheory.CBC.SatakeParameterExistence.of_fin (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) : UpperTheory.CBC.SSatEx := by sorry
