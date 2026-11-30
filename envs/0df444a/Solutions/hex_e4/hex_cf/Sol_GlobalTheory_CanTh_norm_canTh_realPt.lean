-- Prove2me | solution 1 for GlobalTheory.CanTh.norm_canTh_realPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:55:46.053615+00:00
-- url     : https://prove2.me/submissions/ccb4fdfb-aa21-4c4b-a6af-332579602cc9

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_CanTh_dot_imInv_eq_hermForm_add
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CanTh
theorem _root_.solution (hp : (τ.map Complex.im).PosDef) (a b : Fin g → ℝ)
    (p : Fin g ⊕ Fin g → ℝ) :
    ‖canTh τ a b (realPt τ p)‖ ^ 2 *
        Real.exp (-π * (hermForm (imInv τ) (realPt τ p) (realPt τ p)).re) =
      ‖thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (realPt τ p)‖ ^ 2 *
        Real.exp (-2 * π * ((fun i => p (.inr i)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun i => p (.inr i))) := by
  have hQ : realPt τ p ⬝ᵥ imInv τ *ᵥ realPt τ p =
      hermForm (imInv τ) (realPt τ p) (realPt τ p) +
        2 * I * (realPt τ p ⬝ᵥ fun i => (p (.inr i) : ℂ)) := by
    have h := dot_imInv_eq_hermForm_add hp (fun i => p (.inr i)) (fun i => p (.inl i)) (realPt τ p)
    rw [realPt_apply] at h ⊢
    exact h
  have hIm : (realPt τ p ⬝ᵥ fun i => (p (.inr i) : ℂ)).im =
      (fun i => p (.inr i)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun i => p (.inr i) := by
    rw [realPt_apply]
    simp [dotProduct, mulVec, Complex.mul_im, Finset.mul_sum, mul_comm, mul_left_comm]
  have hre : ((π : ℂ) / 2 * (hermForm (imInv τ) (realPt τ p) (realPt τ p) +
      2 * I * (realPt τ p ⬝ᵥ fun i => (p (.inr i) : ℂ)))).re =
      π / 2 * (hermForm (imInv τ) (realPt τ p) (realPt τ p)).re -
        π * (realPt τ p ⬝ᵥ fun i => (p (.inr i) : ℂ)).im := by
    simp [Complex.mul_re]
    ring
  have key : ∀ A B C T : ℝ, 2 * A + B = C → Real.exp A ^ 2 * T * Real.exp B = T * Real.exp C := by
    intro A B C T h
    rw [← h, Real.exp_add, sq, ← Real.exp_add A A, two_mul]
    ring
  rw [canTh, hQ, norm_mul, mul_pow, Complex.norm_exp, hre, hIm]
  apply key
  ring
end GlobalTheory.CanTh
