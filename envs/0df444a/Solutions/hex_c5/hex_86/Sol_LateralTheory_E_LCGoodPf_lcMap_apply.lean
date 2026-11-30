-- Prove2me | solution 1 for LateralTheory.E.LCGoodPf.lcMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:26.262298+00:00
-- url     : https://prove2.me/submissions/f7c61887-6496-42be-a8a1-7672dd6832ce

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_LCGoodPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory.E.t_E1Cut
open LateralTheory LateralTheory.E LateralTheory.E.LCGoodPf
namespace LateralTheory.E.LCGoodPf
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {Y : Type}
    (φ : LocallyConstant (PrimeSpectrum A) Y) (z : PrimeSpectrum B) :
    lcMap f φ z = φ (PrimeSpectrum.comap f z) := rfl
end LateralTheory.E.LCGoodPf
