-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.convergesAt_of_norm_coeffB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:30:28.01562+00:00
-- url     : https://prove2.me/submissions/e98715c4-30a9-4585-a718-a6135e105e0a

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.B} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ n, ‖T.coeffB b n‖ ≤ θ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ConvergesAt (T.coeffB b) ρ := by
  refine convergesAt_of_eventually hρ0 (T.coeffB_neg_exists b) fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (θ + 1) by positivity) hρ1
  refine ⟨K, fun n hn => ?_⟩
  lift n to ℕ using (by omega)
  have hn' : K ≤ n := by exact_mod_cast hn
  rw [zpow_natCast]
  calc ‖T.coeffB b n‖ * ρ ^ n ≤ (θ + 1) * ρ ^ K :=
        mul_le_mul (by linarith [h n]) (pow_le_pow_of_le_one hρ0.le hρ1.le hn') (by positivity)
          (by linarith)
    _ ≤ (θ + 1) * (ε / (θ + 1)) := mul_le_mul_of_nonneg_left hK.le (by linarith)
    _ = ε := by field_simp
end GroundTheory.PAdicHodge.TeichLift
