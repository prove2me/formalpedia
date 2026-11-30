-- Prove2me | solution 1 for GlobalTheory.T.absIrrDistinct_map_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:15:58.059733+00:00
-- url     : https://prove2.me/submissions/804b0dec-9efd-41e3-a4bf-ff005f93403e

import Mathlib
import Definitions.hex_09.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjective
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjectiveStatement
import Theorems.hex_d7.hex_ca.Thm_GlobalTheory_absIrrDistinct_matRep_mapM_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L), Function.Surjective f → ∀ {a : ℕ} (M : Γ →* Matrix (Fin a) (Fin a) k), AbsIrrDistinct (matRep M) → AbsIrrDistinct (matRep (mapM f M)) := by
  first | exact @GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective | exact GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective | (intros; apply GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective <;> assumption)
end _root_.GlobalTheory.T
