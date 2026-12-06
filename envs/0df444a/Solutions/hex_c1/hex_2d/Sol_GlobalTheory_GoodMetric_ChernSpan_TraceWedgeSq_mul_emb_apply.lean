-- Prove2me | solution 1 for GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.mul_emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:57.033346+00:00
-- url     : https://prove2.me/submissions/e97bcf2b-750f-4bbf-a0f3-94b7dce51f9c

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
import Theorems.hex_f1.hex_6b.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_sum_mul_embF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
theorem _root_.solution {n : Type} (A : Matrix n (Fin M × Fin M) R) (x : n) (r : Pair M) :
    (A * emb R M) x r = A x (r.1.1, r.1.2) - A x (r.1.2, r.1.1) := by
  rw [Matrix.mul_apply]
  exact sum_mul_embF (fun y => A x y) r.1.1 r.1.2
end GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
