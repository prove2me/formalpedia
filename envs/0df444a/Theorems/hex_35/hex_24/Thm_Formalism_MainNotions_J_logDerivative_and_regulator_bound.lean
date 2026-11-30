-- Prove2me | Theorems.hex_35.hex_24.Thm_Formalism_MainNotions_J_logDerivative_and_regulator_bound
-- name    : Formalism.MainNotions.J.logDerivative_and_regulator_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:27.79514+00:00
-- url     : https://prove2.me/theorems/3524bed1-0f5e-508e-9fe0-a6add6a2a7f5
-- title:
--   J: log Derivative and regulator bound
-- statement:
--   The J construction uses the log Derivative and regulator bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLf.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLf.lean#L11-L52

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV

theorem Formalism.MainNotions.J.logDerivative_and_regulator_bound (D : D7) (L : SizeData₂ D) (hdl : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps)
    (hrd : 1 ≤ D.host.rdE) (hx : 16 ≤ L.sc.x) :
    LocalQuadraticParts.adm23 L := by sorry
