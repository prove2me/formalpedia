-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.zero_of_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:11.629126+00:00
-- url     : https://prove2.me/submissions/bd191b97-ab90-442b-a369-0c3eb472d0ce

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_5e.hex_48.Thm_LateralTheory_E_IdemCoverPf_E_mul_alg
import Theorems.hex_9e.hex_71.Thm_LateralTheory_E_IdemCoverPf_unit_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution (a : C) (h : Ei a ∉ r) : algebraMap (D C) L (algebraMap C (D C) a) = 0 := by
  have h' := congrArg (algebraMap (D C) L) (E_mul_alg a)
  rw [map_mul, map_zero] at h'
  exact (unit_of r _ h).mul_right_eq_zero.1 h'
end LateralTheory.E.IdemCoverPf
