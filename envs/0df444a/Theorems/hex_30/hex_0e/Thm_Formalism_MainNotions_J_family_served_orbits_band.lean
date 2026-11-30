-- Prove2me | Theorems.hex_30.hex_0e.Thm_Formalism_MainNotions_J_family_served_orbits_band
-- name    : Formalism.MainNotions.J.family_served_orbits_band
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:14.811336+00:00
-- url     : https://prove2.me/theorems/300e3835-61df-529b-bbb0-7db122d9196a
-- title:
--   J: family served orbits band
-- statement:
--   The J construction uses the family served orbits band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L24-L29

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

theorem Formalism.MainNotions.J.family_served_orbits_band {eps : ℝ} (Fm : FamP eps) (h33 : Formalism.MainNotions.CornerGLContinuity.FamilyOrdersLargePrimeBoundConstant Fm) (h32 : Formalism.MainNotions.CornerGLContinuity.FamilyBadPrimeBound Fm) :
    Formalism.MainNotions.LocalQuadraticParts.G3BoundFamily Fm := by sorry
