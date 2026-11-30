-- Prove2me | solution 1 for GroundTheory.PAdicHodge.convergesAt_of_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:14.444883+00:00
-- url     : https://prove2.me/submissions/a3e853ec-03b8-4f02-b141-0069a65c2961

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox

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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {a : ℤ → K} {ρ σ Y : ℝ} (hσ0 : 0 < σ) (hσρ : σ < ρ)
    (hneg : ∃ N, ∀ n < N, a n = 0) (h : ∀ n, ‖a n‖ * ρ ^ n ≤ Y) : ConvergesAt a σ := by
  have hρ0 : 0 < ρ := hσ0.trans hσρ
  have hY : 0 ≤ Y := (mul_nonneg (norm_nonneg _) (zpow_pos hρ0 0).le).trans (h 0)
  have hsr0 : 0 ≤ σ / ρ := by positivity
  have hsr1 : σ / ρ < 1 := by rwa [div_lt_one hρ0]
  refine convergesAt_of_eventually hσ0 hneg fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (Y + 1) by positivity) hsr1
  refine ⟨M, fun n hn => ?_⟩
  lift n to ℕ using (by omega)
  have hn' : M ≤ n := by exact_mod_cast hn
  rw [zpow_natCast]
  calc ‖a n‖ * σ ^ n = (‖a n‖ * ρ ^ (n : ℤ)) * (σ / ρ) ^ n := by
        rw [div_pow, zpow_natCast]; field_simp
    _ ≤ Y * (σ / ρ) ^ M :=
        mul_le_mul (h n) (pow_le_pow_of_le_one hsr0 hsr1.le hn') (by positivity) hY
    _ ≤ (Y + 1) * (ε / (Y + 1)) := mul_le_mul (by linarith) hM.le (by positivity) (by linarith)
    _ = ε := by field_simp
end GroundTheory.PAdicHodge
