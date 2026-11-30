-- Prove2me | solution 1 for GlobalTheory.OffDiagUnitary.sum_sq_norm_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:18.980646+00:00
-- url     : https://prove2.me/submissions/92d77cd1-0d72-45df-a88d-4c72f1c7e76d

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalBlockSumSqNormBlockUnitaryInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagUnitary
namespace GlobalTheory.OffDiagUnitary
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = trace (Mᴴ * M) := by
  simp only [trace, diag, mul_apply, conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
end GlobalTheory.OffDiagUnitary
