-- Prove2me | solution 1 for GlobalTheory.continuous_schwartzJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:55.286493+00:00
-- url     : https://prove2.me/submissions/6a2816de-7586-4345-b5de-d529855bc017

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
import Theorems.hex_99.hex_bd.Thm_GlobalTheory_norm_schwartzJet_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory
theorem _root_.solution (K N : ℕ) : Continuous (schwartzJet (V := V) K N) := by
  refine (schwartz_withSeminorms ℂ V ℂ).continuous_normedSpace_rng _ (schwartzJet K N)
    ⟨Finset.Iic (K, N), 2 ^ K, fun f => ?_⟩
  have h := norm_schwartzJet_le K N f
  refine h.trans (le_of_eq ?_)
  rw [Seminorm.smul_apply, NNReal.smul_def]
  simp only [NNReal.coe_pow, NNReal.coe_ofNat]
  rfl
end GlobalTheory
