-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_exists_partner_1efec1fe56d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:13:19.711304+00:00
-- url     : https://prove2.me/submissions/b5c51905-7fbe-48fe-95e0-de10ad4c0675

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_ec.hex_99.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
import Theorems.hex_85.hex_c8.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_neg_8400db6ecaeb
import Theorems.hex_de.hex_a4.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_one_8025f7b926c8
import Theorems.hex_ab.hex_5c.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db
import Theorems.hex_03.hex_4a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_eq_7f64b62496fb
import Theorems.hex_bb.hex_e0.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_framePair_d01c16b791a8
import Theorems.hex_51.hex_04.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_left_1f8cd9c2908f
import Theorems.hex_43.hex_fe.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e
import Theorems.hex_df.hex_a6.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_mul_e3ac0388243e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {H : Matrix ι ι E}
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution [CharZero K] (hH : IsHermitianFor (conjHom K E) H) (hHu : IsUnit H.det)
    {Y : Matrix ι (Fin p) (R ⊗[K] E)} (hY : IsFree Y) (hY0 : gram K E R H Y = 0) :
    ∃ Z : Matrix ι (Fin p) (R ⊗[K] E), gram K E R H Z = 0 ∧ framePair K E R H Z Y = 1 := by
  obtain ⟨L, hL⟩ := hY
  have hHmu : IsUnit (Hm K R H).det := by
    have hdet : (Hm K R H).det = (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E) H.det := by
      rw [Hm, AlgHom.map_det]
      rfl
    rw [hdet]
    exact hHu.map _
  set Z' := (Hm K R H)⁻¹ * cT K E R L with hZ'
  have hYZ' : framePair K E R H Y Z' = 1 := by
    rw [framePair_eq, hZ', ← Matrix.mul_assoc, Matrix.mul_assoc (cT K E R Y),
      Matrix.mul_nonsing_inv _ hHmu, Matrix.mul_one, ← cT_mul, hL, cT_one]
  have hZ'Y : framePair K E R H Z' Y = 1 := by
    rw [← cT_framePair hH, hYZ', cT_one]
  set S := gram K E R H Z' with hS
  have hSh : cT K E R S = S := cT_framePair hH Z' Z'
  refine ⟨Z' + Y * (-((2 : K)⁻¹ • S)), ?_, ?_⟩
  · have hT : cT K E R (-((2 : K)⁻¹ • S)) = -((2 : K)⁻¹ • S) := by
      rw [cT_neg, cT_smul, hSh]
    have h2 : ((2 : K)⁻¹ + (2 : K)⁻¹) = 1 := by
      rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
    rw [gram_add_mul hH, hY0, hYZ', cT_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, ← hS, hT, add_assoc, ← neg_add, ← add_smul, h2, one_smul,
      add_neg_cancel]
  · rw [framePair_add_left, framePair_mul_left, show framePair K E R H Y Y = gram K E R H Y from rfl,
      hY0, Matrix.mul_zero, add_zero, hZ'Y]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
