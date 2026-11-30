-- Prove2me | Theorems.hex_2c.hex_3a.Thm_Formalism_MainNotions_J_tau_size_bound_mono
-- name    : Formalism.MainNotions.J.tau_size_bound_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:14.350234+00:00
-- url     : https://prove2.me/theorems/2c3a4f12-3998-501d-aea1-ea19070d8397
-- title:
--   J: tau size bound mono
-- statement:
--   The J construction uses the tau size bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L48-L72

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.tau_size_bound_mono (Gi : Inst D L) (K : Consts) {C C' : ℝ} (hC : C ≤ C')
    (h : Formalism.MainNotions.CornerGLContinuity.CutSizes D L Gi K C) : Formalism.MainNotions.CornerGLContinuity.CutSizes D L Gi K C' := by sorry
