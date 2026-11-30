-- Prove2me | Theorems.hex_06.hex_cc.Thm_UpperTheory_adelicNorm_det_le_height_pow
-- name    : UpperTheory.adelicNorm_det_le_height_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:03:59.19817+00:00
-- url     : https://prove2.me/theorems/06cc06a3-cf49-580d-8aa6-b9a768568190
-- title:
--   Upper Theory: adelic Norm det le height pow
-- statement:
--   The Upper Theory construction uses the adelic Norm det le height pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicNormDetLeHeightPow.lean#L29-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicNormDetLeHeightPow.lean#L29-L55

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_b7.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormDetLeHeightPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic.Reduction IsDedekindDomain

theorem UpperTheory.adelicNorm_det_le_height_pow :
    UpperTheory.V.Fb.DetBound := by sorry
