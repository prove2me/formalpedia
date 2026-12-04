-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:12:53.010267+00:00
-- url     : https://prove2.me/submissions/65ab7fbf-81c4-41b4-8b24-16816c07f9ba

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_30.hex_74.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_cT_962feec80f14
import Theorems.hex_ec.hex_99.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
import Theorems.hex_ab.hex_5c.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db
import Theorems.hex_87.hex_dc.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a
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
theorem _root_.solution [CharZero K] (hH : IsHermitianFor (conjHom K E) H)
    {Z : Matrix ι (Fin p) (R ⊗[K] E)} (hZ : gram K E R H Z = 0) {X : Matrix ι (Fin p) (R ⊗[K] E)}
    (hX : IsUnit (framePair K E R H Z X).det) {S : Matrix (Fin p) (Fin p) (R ⊗[K] E)}
    (hS : cT K E R S = S) :
    gram K E R H (X + Z * shiftT (H := H) Z X S) = gram K E R H X + S := by
  set a := framePair K E R H Z X with ha
  have hcu : IsUnit (cT K E R a).det := by
    rw [det_cT]
    exact hX.map _
  have h1 : cT K E R a * shiftT (H := H) Z X S = (2 : K)⁻¹ • S := by
    rw [shiftT, ← ha, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcu, Matrix.one_mul]
  have h2 : cT K E R (shiftT (H := H) Z X S) * a = (2 : K)⁻¹ • S := by
    have := congrArg (cT K E R) h1
    rwa [cT_mul, cT_cT, cT_smul, hS] at this
  rw [gram_add_mul hH, hZ, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← ha, h1, h2,
    add_assoc, ← add_smul]
  congr 1
  have : ((2 : K)⁻¹ + (2 : K)⁻¹) = 1 := by
    rw [← two_mul, mul_inv_cancel₀ (two_ne_zero)]
  rw [this, one_smul]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
