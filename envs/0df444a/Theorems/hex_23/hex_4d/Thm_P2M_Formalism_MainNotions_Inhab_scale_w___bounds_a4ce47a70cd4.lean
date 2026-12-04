-- Prove2me | Theorems.hex_23.hex_4d.Thm_P2M_Formalism_MainNotions_Inhab_scale_w___bounds_a4ce47a70cd4
-- name    : P2M_Formalism_MainNotions_Inhab_scale_w___bounds_a4ce47a70cd4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:10.144247+00:00
-- url     : https://prove2.me/theorems/234df10b-2bbf-55f5-8bcc-15bd062252c2
-- title:
--   P2 M Formalism Main Notions Inhab scale w   bounds a4ce47a70cd4: P2 M Formalism Main Notions Inhab scale w   bounds a4ce47a70cd4
-- statement:
--   The P2 M Formalism Main Notions Inhab scale w   bounds a4ce47a70cd4 construction uses the P2 M Formalism Main Notions Inhab scale w   bounds a4ce47a70cd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L58-L70

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField

theorem P2M_Formalism_MainNotions_Inhab_scale_w___bounds_a4ce47a70cd4 (sc : Scale) (n : ℕ) (hn : 1 ≤ n) : 0 ≤ sc.w'' n ∧ sc.w'' n ≤ sc.b := by sorry

alias «Formalism».«MainNotions».«Inhab».«scale_w''_bounds» := P2M_Formalism_MainNotions_Inhab_scale_w___bounds_a4ce47a70cd4
