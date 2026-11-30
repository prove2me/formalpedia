-- Prove2me | Theorems.hex_35.hex_45.Thm_Formalism_MainNotions_LemmaBAlt_img_wedge
-- name    : Formalism.MainNotions.LemmaBAlt.img_wedge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:17.282906+00:00
-- url     : https://prove2.me/theorems/35457681-81e2-5d53-8105-0152e8c44081
-- title:
--   Lemma BAlt: img wedge
-- statement:
--   The Lemma BAlt construction uses the img wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L121-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean#L121-L161

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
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
variable {k : ℕ} {A : Type*} [CommRing A]

theorem Formalism.MainNotions.LemmaBAlt.img_wedge (m : Matrix (Fin k) (Fin k) A) (I : Finset (Fin k)) :
    ∀ a, (a ∈ I → Wop (m a) (img m I) = 0) ∧
      (a ∉ I → Wop (m a) (img m I) = exteriorSign A (insert a I) a • img m (insert a I)) := by sorry
