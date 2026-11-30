-- Prove2me | solution 1 for GlobalTheory.BK.HatInj.lastMax_E_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:52.607576+00:00
-- url     : https://prove2.me/submissions/f97a2336-1d8e-47f8-8340-9a5b000b9d45

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
import Theorems.hex_79.hex_20.Thm_GlobalTheory_BK_HatInj_lastMax_E_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]
namespace GlobalTheory.BK.HatInj
theorem _root_.solution {h : K⟦X⟧} {d : ℕ}
    (H : LastMax (fun n => ‖coeff n h‖ * rad l (1 / e) ^ n) d) (m : ℕ) :
    LastMax (fun n => ‖coeff n (E K l e ^ m * h)‖ * rad l (1 / e) ^ n) (d + m * e) := by
  induction m with
  | zero => simpa using H
  | succ m ih =>
    have h' := lastMax_E_mul l e ih
    rw [← mul_assoc, ← pow_succ'] at h'
    have hidx : d + (m + 1) * e = d + m * e + e := by ring
    rw [hidx]
    exact h'
end GlobalTheory.BK.HatInj
