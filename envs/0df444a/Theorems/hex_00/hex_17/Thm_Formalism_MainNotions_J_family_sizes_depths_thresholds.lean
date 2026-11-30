-- Prove2me | Theorems.hex_00.hex_17.Thm_Formalism_MainNotions_J_family_sizes_depths_thresholds
-- name    : Formalism.MainNotions.J.family_sizes_depths_thresholds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:13.957585+00:00
-- url     : https://prove2.me/theorems/00175b3a-28c4-5257-82f1-23ecb8b1c5ff
-- title:
--   J: family sizes depths thresholds
-- statement:
--   The J construction uses the family sizes depths thresholds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L88-L98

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

theorem Formalism.MainNotions.J.family_sizes_depths_thresholds {eps : ℝ} (Fm : FamP eps) (h1 : Formalism.MainNotions.CornerGLContinuity.FamilyCutSizes Fm) (h2 : Formalism.MainNotions.CornerGLContinuity.FamilyWeightSumBound Fm)
    (h3 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ExcSplit (Fm.L x i)) : Formalism.MainNotions.LocalQuadraticParts.AddedTermFamily Fm := by sorry
