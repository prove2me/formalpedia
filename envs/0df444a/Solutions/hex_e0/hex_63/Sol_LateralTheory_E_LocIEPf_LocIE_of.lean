-- Prove2me | solution 1 for LateralTheory.E.LocIEPf.LocIE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:56.919538+00:00
-- url     : https://prove2.me/submissions/d57ca348-1367-4360-aeed-bc66b2d1cb24

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf
import Theorems.hex_8a.hex_49.Thm_LateralTheory_E_LocIEPf_isColim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LocIEPf
variable {A : Type} [CommRing A]
variable (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]
namespace LateralTheory.E.LocIEPf
theorem _root_.solution : LateralTheory.E.t_E3Cut.LocIE := by
  intro A B _ _ _ S _
  obtain ⟨hc⟩ := isColim S B
  refine ⟨DivS S, inferInstance, inferInstance, F S, tN S, sN S B, hc, fun j => ⟨?_, ?_⟩⟩
  · change (algebraMap A (Localization.Away (val j))).Etale
    rw [RingHom.etale_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway (val j)
  · ext1; ext x
    exact lB_alg S B j x
end LateralTheory.E.LocIEPf
