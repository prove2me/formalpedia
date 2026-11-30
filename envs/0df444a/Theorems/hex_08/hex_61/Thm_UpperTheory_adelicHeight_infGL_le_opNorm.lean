-- Prove2me | Theorems.hex_08.hex_61.Thm_UpperTheory_adelicHeight_infGL_le_opNorm
-- name    : UpperTheory.adelicHeight_infGL_le_opNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:09:11.382245+00:00
-- url     : https://prove2.me/theorems/08617342-b08a-5b9b-9b02-87f950327f78
-- title:
--   Upper Theory: adelic Height inf GL le op Norm
-- statement:
--   The Upper Theory construction uses the adelic Height inf GL le op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicHeightInfGLLeOpNorm.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AdelicHeightInfGLLeOpNorm.lean#L27-L44

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_76.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightInfGLLeOpNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.adelicHeight_infGL_le_opNorm :
    UpperTheory.V.Fb.HeightLe := by sorry
