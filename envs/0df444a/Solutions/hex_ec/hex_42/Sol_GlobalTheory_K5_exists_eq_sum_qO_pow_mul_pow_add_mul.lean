-- Prove2me | solution 1 for GlobalTheory.K5.exists_eq_sum_qO_pow_mul_pow_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:55:13.889774+00:00
-- url     : https://prove2.me/submissions/b2c199e6-2155-4f88-b555-014f866ad082

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_76.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombinationStatement
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModP
import Theorems.hex_18.hex_dd.Thm_GlobalTheory_K5_qO_pow_eq
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_K5_exists_lau_add_p_mul
import Theorems.hex_14.hex_e5.Thm_GlobalTheory_T_laurentSeriesPadic_exists_pthPower_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5
namespace GlobalTheory.K5
theorem _root_.solution (p : ℕ) [Fact p.Prime] (x : O0 p) :
    ∃ (g : Fin p → O0 p) (h : O0 p), x = ∑ j : Fin p, qO p ^ (j : ℕ) * g j ^ p + (p : O0 p) * h := by
  obtain ⟨f, z, rfl⟩ := exists_lau_add_p_mul p x
  obtain ⟨g, h, hf⟩ := GlobalTheory.T.laurentSeriesPadic_exists_pthPower_combination p f
  refine ⟨fun j => algebraMap (Lau p) (O0 p) (g j), algebraMap (Lau p) (O0 p) h + z, ?_⟩
  rw [hf, map_add, map_sum, map_mul, map_natCast]
  simp only [map_mul, map_pow, qO_pow_eq]
  ring
end GlobalTheory.K5
