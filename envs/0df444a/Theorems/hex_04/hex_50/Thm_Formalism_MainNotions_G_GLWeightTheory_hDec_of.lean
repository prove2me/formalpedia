-- Prove2me | Theorems.hex_04.hex_50.Thm_Formalism_MainNotions_G_GLWeightTheory_hDec_of
-- name    : Formalism.MainNotions.G.GLWeightTheory.hDec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:51:40.823194+00:00
-- url     : https://prove2.me/theorems/04506eeb-1aeb-422a-b7c3-9abee2b2c997
-- title:
--   GLWeight Theory: h Dec of
-- statement:
--   The GLWeight Theory construction uses the h Dec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L376-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L376-L377

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.hDec_of {p : ℕ} (hp : p.Prime) (h : HdU p) : HDec p := by sorry
