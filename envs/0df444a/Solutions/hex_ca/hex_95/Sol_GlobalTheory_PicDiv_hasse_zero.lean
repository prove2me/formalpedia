-- Prove2me | solution 1 for GlobalTheory.PicDiv.hasse_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:17:27.406416+00:00
-- url     : https://prove2.me/submissions/518d344d-7d6e-427c-9c1c-726bd5b050a1

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Theorems.hex_f2.hex_52.Thm_GlobalTheory_PicDiv_coeff_hasse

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
theorem _root_.solution (φ : PowerSeries R) : hasse 0 φ = φ := by
  ext n; simp [coeff_hasse]
end GlobalTheory.PicDiv
