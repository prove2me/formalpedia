-- Prove2me | solution 1 for GlobalTheory.PicDiv.coeff_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:51.922505+00:00
-- url     : https://prove2.me/submissions/bdd1cacf-86c6-4f1d-836f-9b0a661f4424

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]
namespace GlobalTheory.PicDiv
theorem _root_.solution (l n : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff n (hasse l φ) = ((n + l).choose l : R) * PowerSeries.coeff (n + l) φ := by
  simp [hasse]
end GlobalTheory.PicDiv
