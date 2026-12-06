-- Prove2me | solution 2 for GlobalTheory.T.exists_ge_tsum_pow_ne_zero_of_single_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:37.939894+00:00
-- url     : https://prove2.me/submissions/f087df55-1854-4149-abb8-fd764a876d88

import Mathlib
import Definitions.hex_29.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnit
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnitStatement
import Theorems.hex_52.hex_ae.Thm_GlobalTheory_tsum_pow_eventually_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} (a : ι → ℂ) (i0 : ι) (k0 : ℕ), a i0 = 1 → (∀ i, ‖a i‖ ≤ 1) → (∀ i, i ≠ i0 → ‖a i‖ < 1) → Summable (fun i => ‖a i‖ ^ k0) → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∑' i, a i ^ k ≠ 0 := by
  first | exact @GlobalTheory.tsum_pow_eventually_ne_zero | exact GlobalTheory.tsum_pow_eventually_ne_zero | (intros; apply GlobalTheory.tsum_pow_eventually_ne_zero <;> assumption)
end _root_.GlobalTheory.T
