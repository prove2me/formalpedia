-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.SqZero.d01_d10_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:34.555886+00:00
-- url     : https://prove2.me/submissions/ba12b0fe-9820-4308-abcf-d8d1fd0556dd

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
import Theorems.hex_f4.hex_89.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d_one_zero_eq_dEps_neg_I
import Theorems.hex_88.hex_4f.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d_zero_one_eq_dEps_I
import Theorems.hex_4f.hex_2a.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_fderiv_d10
import Theorems.hex_dc.hex_23.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_fderiv_d01
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_diff_fderiv
import Theorems.hex_09.hex_67.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_symm2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (ψ : E → ℂ) (b : E) (hψ : ContDiff ℝ 2 ψ)
include hψ
namespace GlobalTheory.TorsionForm.Fibrewise.SqZero
theorem _root_.solution (x y : E) :
    d01 (fun b' => d10 ψ b' x) b y = d10 (fun b' => d01 ψ b' y) b x := by
  have hd := diff_fderiv ψ b hψ
  rw [d_zero_one_eq_dEps_I, d_one_zero_eq_dEps_neg_I, fderiv_d10 ψ b hd, fderiv_d10 ψ b hd, fderiv_d01 ψ b hd, fderiv_d01 ψ b hd,
    symm2 ψ b hψ y x, symm2 ψ b hψ y (Complex.I • x), symm2 ψ b hψ (Complex.I • y) x,
    symm2 ψ b hψ (Complex.I • y) (Complex.I • x)]
  ring
end GlobalTheory.TorsionForm.Fibrewise.SqZero
