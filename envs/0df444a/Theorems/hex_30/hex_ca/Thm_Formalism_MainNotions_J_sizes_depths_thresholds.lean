-- Prove2me | Theorems.hex_30.hex_ca.Thm_Formalism_MainNotions_J_sizes_depths_thresholds
-- name    : Formalism.MainNotions.J.sizes_depths_thresholds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:26.160266+00:00
-- url     : https://prove2.me/theorems/30ca9fed-6a15-5e37-8031-513232394519
-- title:
--   J: sizes depths thresholds
-- statement:
--   The J construction uses the sizes depths thresholds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L38-L40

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

theorem Formalism.MainNotions.J.sizes_depths_thresholds (Gi : Inst D L) (K : Consts) (C bo : ℝ) (h1 : Formalism.MainNotions.CornerGLContinuity.CutSizes D L Gi K C)
    (h2 : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C bo) (h3 : ExcSplit L) : Formalism.MainNotions.LocalQuadraticParts.HerrCocycleExtensionClass Gi K C bo := by sorry
