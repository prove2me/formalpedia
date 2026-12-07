-- Prove2me | solution 1 for GlobalTheory.SchrGrowth.abs_pair_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:50.23558+00:00
-- url     : https://prove2.me/submissions/f3266df9-ec6b-4c9f-b5f7-215ba18de8af

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_9f.hex_01.Thm_GlobalTheory_SchrGrowth_pairCLM_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
namespace GlobalTheory.SchrGrowth
theorem _root_.solution {P : V → V → ℝ} (h : IsPairing P) (x y : V) :
    |P x y| ≤ ‖pairCLM h‖ * ‖x‖ * ‖y‖ := by
  rw [← pairCLM_apply h, ← Real.norm_eq_abs]
  exact (pairCLM h).le_opNorm₂ x y
end GlobalTheory.SchrGrowth
