-- Prove2me | Theorems.hex_1e.hex_ff.Thm_Formalism_MainNotions_J_served_orbits_band_bad_probability
-- name    : Formalism.MainNotions.J.served_orbits_band_bad_probability
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:29.384868+00:00
-- url     : https://prove2.me/theorems/1effbb7c-76c8-4dae-828c-c314accbe77f
-- title:
--   J: served orbits band bad probability
-- statement:
--   The J construction uses the served orbits band bad probability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L20-L22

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

theorem Formalism.MainNotions.J.served_orbits_band_bad_probability (Gi : Inst D L) (K : Consts) (Cb : ℝ) (h33 : Formalism.MainNotions.CornerGLContinuity.OrdersLargePrimeBound D L K)
    (h32 : Formalism.MainNotions.CornerGLContinuity.BadPrimeBound D L Gi Cb) : Formalism.MainNotions.LocalQuadraticParts.adm20 Gi K Cb := by sorry
