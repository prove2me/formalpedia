-- Prove2me | solution 1 for P2M_GlobalTheory_T_tendsto_const_pow_mul_pow_pow_zero__0d227c66ebf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:15:33.02182+00:00
-- url     : https://prove2.me/submissions/a5364327-1693-4efc-bdc0-01bfa702666b

import Mathlib
import Definitions.hex_c5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZero
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
import Theorems.hex_52.hex_4a.Thm_GlobalTheory_tendsto_const_pow_mul_pow_pow_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C r : ℝ) (l : ℕ), 0 ≤ C → 0 ≤ r → r < 1 → 2 ≤ l → Tendsto (fun n : ℕ => C ^ n * r ^ (l ^ n)) atTop (𝓝 0) := by
  first | exact @GlobalTheory.tendsto_const_pow_mul_pow_pow_zero | exact GlobalTheory.tendsto_const_pow_mul_pow_pow_zero | (intros; apply GlobalTheory.tendsto_const_pow_mul_pow_pow_zero <;> assumption)
end _root_.GlobalTheory.T
