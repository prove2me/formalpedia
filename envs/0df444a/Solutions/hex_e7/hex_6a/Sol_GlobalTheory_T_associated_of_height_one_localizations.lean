-- Prove2me | solution 1 for GlobalTheory.T.associated_of_height_one_localizations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:20.027799+00:00
-- url     : https://prove2.me/submissions/73ddf50e-1022-45e1-9119-1c19771fb7c0

import Mathlib
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizations
import Mathlib
import Definitions.hex_cd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizationsStatement
import Theorems.hex_2f.hex_0b.Thm_GlobalTheory_associated_of_associated_at_height_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (a b : A), a ≠ 0 → b ≠ 0 → (∀ (q : Ideal A) [q.IsPrime], q.height = 1 → Associated (algebraMap A (Localization.AtPrime q) a) (algebraMap A (Localization.AtPrime q) b)) → Associated a b := by
  first | exact @GlobalTheory.associated_of_associated_at_height_one | exact GlobalTheory.associated_of_associated_at_height_one | (intros; apply GlobalTheory.associated_of_associated_at_height_one <;> assumption)
end _root_.GlobalTheory.T
