-- Prove2me | solution 3 for Formalism.G0.TopsConditionalProbabilityWindows.w_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:51:56.708486+00:00
-- url     : https://prove2.me/submissions/b55a7210-0434-4c65-a019-eee0afe29da0

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_cb.hex_f5.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.G0
open Formalism.G0.TopsConditionalProbabilityWindows
theorem solution {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a b : ℕ) : 0 ≤ δ ^ a * (1 - δ) ^ b := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
