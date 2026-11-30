-- Prove2me | Theorems.hex_1e.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_plane_card
-- name    : Formalism.MainNotions.LemmaBAlt.plane_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:12:08.966339+00:00
-- url     : https://prove2.me/theorems/1ea39a97-8b8b-4ccc-8c36-5fc620f2fbd3
-- title:
--   Lemma BAlt: plane card
-- statement:
--   The Lemma BAlt construction uses the plane card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L100-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L100-L108

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.plane_card : (univ.filter fun a : Fin (r + K) => a.val < r).card = r := by sorry
