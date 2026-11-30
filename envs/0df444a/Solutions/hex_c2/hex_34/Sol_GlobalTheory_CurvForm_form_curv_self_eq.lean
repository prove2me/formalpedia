-- Prove2me | solution 1 for GlobalTheory.CurvForm.form_curv_self_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T00:01:18.573544+00:00
-- url     : https://prove2.me/submissions/d4d85182-d6bc-46c6-b7cf-5d1c4cbf6059

import Mathlib
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_ff.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureFormSelfEqDualNorm
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_CurvForm_form_mulVec_left
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_CurvForm_form_mulVec_right
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_fe.hex_fd.Thm_GlobalTheory_HermFrame_conjTranspose_mdel
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_HermFrame_curv_eq
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_HermFrame_mdel_transpose
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.CurvForm
namespace GlobalTheory.CurvForm
theorem _root_.solution : ∀ (n g : ℕ) (H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (z : Fin n → ℂ),
    MContDiffAt 2 H z → IsUnit (H z).det → (∀ᶠ x in 𝓝 z, (H x).IsSymm) →
    (∀ᶠ x in 𝓝 z, (H x).IsHermitian) → (∀ ξ η, mddbar H z ξ η = 0) →
    ∀ ξ v, form (H z) (curv H z ξ ξ *ᵥ v) v =
      form (H z)⁻¹ (mdel H z ξ *ᵥ v) (mdel H z ξ *ᵥ v) := by
  intro n g H z h2 hu hs hh hdd ξ v
  have hP : (mdel H z ξ)ᵀ = mdel H z ξ := by
    rw [← mdel_transpose, mdel_congr (hs.mono fun x hx => hx.eq)]
  have hQ : mdbar H z ξ = (mdel H z ξ)ᴴ := (conjTranspose_mdel hh ξ).symm
  have hHt : (H z)ᵀ = H z := hs.self_of_nhds.eq
  have hHi : (H z)⁻¹ᵀ = (H z)⁻¹ := by rw [transpose_nonsing_inv, hHt]
  rw [curv_eq h2 hu, hdd, transpose_zero, Matrix.mul_zero, sub_zero, hHt, hP, hQ]
  set P := mdel H z ξ with hPdef
  have hPc : Pᴴᵀ = Pᴴ := by
    ext i j
    have := congrFun (congrFun hP i) j
    simp only [transpose_apply, conjTranspose_apply] at this ⊢
    rw [this]
  simp only [form_mulVec_left, form_mulVec_right]
  congr 1
  rw [transpose_mul, transpose_mul, transpose_mul, hHi, hP, transpose_transpose, hPc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.CurvForm
