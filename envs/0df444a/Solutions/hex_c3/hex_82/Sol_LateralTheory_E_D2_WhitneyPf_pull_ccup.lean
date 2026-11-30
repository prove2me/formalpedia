-- Prove2me | solution 1 for LateralTheory.E.D2.WhitneyPf.pull_ccup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:58.860542+00:00
-- url     : https://prove2.me/submissions/00a4415e-f940-4535-8298-f2fb7ff4b478

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
import Theorems.hex_fe.hex_24.Thm_LateralTheory_E_D2_WhitneyPf_pull_cast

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
variable [NeZero q]
namespace LateralTheory.E.D2.WhitneyPf
theorem _root_.solution (hA : DivisorNaturality) {E E' : Spc} (f : E ⟶ E') {i j k : ℕ} (a : Ht q E' (2 * i) i)
    (b : Ht q E' (2 * j) j) (hk : i + j = k) : pull _ f _ _ (ccup a b hk) = ccup (pull _ f _ _ a) (pull _ f _ _ b) hk := by
  subst hk; unfold ccup; rw [pull_cast, (hA q).1]
end LateralTheory.E.D2.WhitneyPf
