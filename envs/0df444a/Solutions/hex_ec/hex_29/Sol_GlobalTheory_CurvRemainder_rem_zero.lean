-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.rem_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:28:13.1798+00:00
-- url     : https://prove2.me/submissions/88225f51-f080-4144-9697-42a19dab84b8

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_1d.hex_76.Thm_GlobalTheory_CurvRemainder_proj_nonneg
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_CurvRemainder_proj_le
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {X Y : n → ℂ}
    (h : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w = (σ : ℂ) * form P Y w) :
    |(form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X X).re - σ * (form P Y Y).re|
      ≤ (1 - σ) * (form P₀ Y Y).re := by
  have h' : ∀ w, form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) X w
      = ((1 - σ : ℝ) : ℂ) * form P₀ 0 w + (σ : ℂ) * form P Y w := by
    intro w; rw [h w]; simp [form]
  have e1 := proj_nonneg h₀ h₁ hσ0 hσ1 h'
  have e2 := proj_le h₀ h₁ hσ0 hσ1 h' Y
  have z0 : (form P₀ 0 0).re = 0 := by simp [form]
  have z1 : (form P₀ (0 - Y) (0 - Y)).re = (form P₀ Y Y).re := by
    simp [form, Matrix.mulVec_neg]
  have z2 : (form P (Y - Y) (Y - Y)).re = 0 := by simp [form]
  rw [z0] at e1 e2
  rw [z1, z2] at e2
  rw [abs_le]; constructor <;> nlinarith
end GlobalTheory.CurvRemainder
