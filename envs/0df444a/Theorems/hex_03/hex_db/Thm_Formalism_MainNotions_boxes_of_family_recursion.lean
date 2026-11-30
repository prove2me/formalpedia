-- Prove2me | Theorems.hex_03.hex_db.Thm_Formalism_MainNotions_boxes_of_family_recursion
-- name    : Formalism.MainNotions.boxes_of_family_recursion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:17.913009+00:00
-- url     : https://prove2.me/theorems/03dba28a-1115-5314-8c62-4e8e44b462bf
-- title:
--   Main Notions: boxes of family recursion
-- statement:
--   The Main Notions construction uses the boxes of family recursion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L80-L86

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.boxes_of_family_recursion {eps : ℝ} (Fm : FamP eps) (h : ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm) :
    (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ShortIntervalPrimes.PropTwoSixBoxHypothesis (Fm.D x i) x eps) ∧
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      ∃ Y : ℝ, 1 < Y ∧ Y ≤ x ∧ ShortIntervalPrimes.PairAt Y eps (Fm.D x i).host.q (Fm.D x i).host.d := by sorry
