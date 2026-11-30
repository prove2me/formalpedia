-- Prove2me | solution 1 for GlobalTheory.T.flagCoeffIdealOfLattice_fg_and_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:52:43.733154+00:00
-- url     : https://prove2.me/submissions/ba62f44a-8e71-4b40-9350-ad6acf42eed1

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIff
import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIffStatement
import Theorems.hex_9b.hex_90.Thm_GlobalTheory_RowLatXS_Ia_fg_and_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) (r : ℕ) (T : E) (F : Formalism.MainNotions.S.FlagG S r T) (Λ : Submodule (𝓞 E) S.V) (a : Fin r), Λ.FG → (GlobalTheory.RowLatXS.Ia Λ F a).FG ∧ ∀ t : E, t ∈ GlobalTheory.RowLatXS.Ia Λ F a ↔ ∃ x ∈ Λ, x ∈ F.Xa (a.val + 1) ∧ F.coefX x a = t := by
  first | exact @GlobalTheory.RowLatXS.Ia_fg_and_mem_iff | exact GlobalTheory.RowLatXS.Ia_fg_and_mem_iff | (intros; apply GlobalTheory.RowLatXS.Ia_fg_and_mem_iff <;> assumption)
end _root_.GlobalTheory.T
