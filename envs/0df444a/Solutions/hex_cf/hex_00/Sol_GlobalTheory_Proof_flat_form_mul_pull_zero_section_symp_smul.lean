-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.symp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:49.627602+00:00
-- url     : https://prove2.me/submissions/c4b575b5-766f-4864-a3af-df0dc5d1d032

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
theorem _root_.solution (c : ℝ) (w : Fin 2 → Fl g) : symp g (fun i => c • w i) = c ^ 2 * symp g w := by
  show riem (c • w 0) (c • w 1) = c ^ 2 * riem (w 0) (w 1)
  simp only [riem, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
