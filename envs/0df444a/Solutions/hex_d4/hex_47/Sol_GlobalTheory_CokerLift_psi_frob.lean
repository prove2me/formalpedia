-- Prove2me | solution 1 for GlobalTheory.CokerLift.psi_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:47:26.35211+00:00
-- url     : https://prove2.me/submissions/5fdc87fe-52c9-4313-b334-7e57733a0d28

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
import Theorems.hex_76.hex_6b.Thm_GlobalTheory_CokerLift_coeff_psi
import Theorems.hex_c3.hex_ec.Thm_GlobalTheory_BK_coeff_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CokerLift
open PowerSeries GlobalTheory.BK Matrix
variable {K : Type} [NormedField K]
namespace GlobalTheory.CokerLift
theorem _root_.solution (l : ℕ) [Fact l.Prime] (g : K⟦X⟧) : psi l (frob K l g) = g := by
  ext n
  rw [coeff_psi, coeff_frob, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (Fact.out : l.Prime).pos]
end GlobalTheory.CokerLift
