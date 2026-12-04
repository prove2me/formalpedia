-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.conjTranspose_signForm_diag_eq_signed_sum_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:15.913594+00:00
-- url     : https://prove2.me/submissions/d3b0e0c8-f378-48e7-b445-66f2bbc2bfab

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_d5.hex_ab.Thm_GlobalTheory_PsCo_PcdConjLow_mul_signMatrix_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution (N : Matrix (Fin n) (Fin n) ℂ) (c : Fin n) :
    (Nᴴ * Jm ε * N) c c = ((∑ i, (if ε i = true then (1 : ℝ) else -1) * ‖N i c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_signMatrix_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have h := Complex.conj_mul' (N i c)
  split_ifs
  · push_cast; linear_combination h
  · push_cast; linear_combination -h
end GlobalTheory.PsCo.PcdConjLow
