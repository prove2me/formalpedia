-- Prove2me | solution 1 for LateralTheory.E.D2.WhitneyPf.ccup_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:53.271158+00:00
-- url     : https://prove2.me/submissions/d83215de-6451-4524-9224-c5897dd675a1

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
import Theorems.hex_7b.hex_6d.Thm_LateralTheory_E_D2_WhitneyPf_cast_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}
namespace LateralTheory.E.D2.WhitneyPf
theorem _root_.solution {E : Spc} {i j k : ℕ} (b : Ht q E (2 * j) j) (hk : i + j = k) :
    ccup (0 : Ht q E (2 * i) i) b hk = 0 := by
  unfold ccup; rw [map_zero, AddMonoidHom.zero_apply, cast_zero]
end LateralTheory.E.D2.WhitneyPf
