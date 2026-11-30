-- Prove2me | Theorems.hex_15.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_bT_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nd_bT_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:37.471726+00:00
-- url     : https://prove2.me/theorems/15fba0b9-119b-59c4-a224-d4f6b4f22b5e
-- title:
--   Pf: nd b T le
-- statement:
--   The Pf construction uses the nd b T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L108-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L108-L163

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nd_bT_le (hS : Formalism.MainNotions.SizesAt L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 5 / 4 * L.sc.a := by sorry
