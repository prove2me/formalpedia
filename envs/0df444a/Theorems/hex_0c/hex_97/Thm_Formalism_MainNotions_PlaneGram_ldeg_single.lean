-- Prove2me | Theorems.hex_0c.hex_97.Thm_Formalism_MainNotions_PlaneGram_ldeg_single
-- name    : Formalism.MainNotions.PlaneGram.ldeg_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:07:15.842472+00:00
-- url     : https://prove2.me/theorems/0c97e1cc-37da-46f7-8e4f-51e4d9ed9322
-- title:
--   Plane Gram: ldeg single
-- statement:
--   The Plane Gram construction uses the ldeg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/AddMemSupportOfMemSupportCoefOut.lean#L663-L677
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/AddMemSupportOfMemSupportCoefOut.lean#L663-L677

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {L : Type} {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.ldeg_single [DecidableEq L] (i : L) (b : Fin r) (k : ℕ) (j : L) :
    ldeg (Finsupp.single (i, b) k) j = if j = i then k else 0 := by sorry
