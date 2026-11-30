-- Prove2me | solution 1 for KStar.TotallyRealRoots.isOpen_iff_isClosed_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:03.560559+00:00
-- url     : https://prove2.me/submissions/80c580ea-362c-4261-a016-9650273904b3

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Theorems.hex_ca.hex_5b.Thm_KStar_TotallyRealRoots_isOpen_iff_princ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution (U : Subgroup ℤ_[l]ˣ) :
    IsOpen (U : Set ℤ_[l]ˣ) ↔ IsClosed (U : Set ℤ_[l]ˣ) ∧ U.FiniteIndex := by
  constructor
  · intro h
    refine ⟨U.isClosed_of_isOpen h, ?_⟩
    obtain ⟨a, ha⟩ := (isOpen_iff_princ_le U).mp h
    haveI : (princ l a).FiniteIndex := Subgroup.finiteIndex_ker (redPow l a)
    exact Subgroup.finiteIndex_of_le ha
  · rintro ⟨hc, hf⟩
    exact U.isOpen_of_isClosed_of_finiteIndex hc
end KStar.TotallyRealRoots
