-- Prove2me | solution 1 for GlobalTheory.RealDecay.realDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:57:39.457841+00:00
-- url     : https://prove2.me/submissions/0d091f0a-d0b2-4052-a422-af762291c3e7

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_11.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientSummable
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotient
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffPolynomialDecayRealDirections
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_RealDecay_step_bound
import Theorems.hex_77.hex_a5.Thm_GlobalTheory_RealDecay_coeff_bounded
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_80.hex_0d.Thm_GlobalTheory_ThetaSquare_derSkew
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.RealDecay
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.RealDecay
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ θ : InfFam D, IsInfFam θ →
    ∀ (S T : HSp D) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
    ∀ f f₀ : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T f₀ →
    ∀ (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (k : ℕ), ∃ C : ℝ, ∀ w : WO S T,
      ‖deriv (fun t : ℝ => ψ (symplO S T (lineAt θ τ z t) w)) 0‖ ^ k * ‖thPair μ 𝓕 f (heisO ψ S T w f₀)‖ ≤ C := by
  intro D ψ hψ θ hθ S T μ 𝓕 hc f f₀ h h₀ τ z k
  obtain ⟨hμ, h𝓕, h1⟩ := hc
  have DS := GlobalTheory.ThetaSquare.derSkew (V := S) (W := T) hψ hθ τ z
  induction k generalizing f f₀ with
  | zero =>
    obtain ⟨C, hC⟩ := coeff_bounded hψ S T (μ := μ) (𝓕 := 𝓕) (by rw [h1]; exact ENNReal.one_lt_top) h h₀
    exact ⟨C, fun w => by rw [pow_zero, one_mul]; exact hC w⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := ih _ f₀ (DS.2.1 f h) h₀
    obtain ⟨C₂, hC₂⟩ := ih f _ h (DS.2.1 f₀ h₀)
    refine ⟨C₁ + C₂, fun w => ?_⟩
    have hs := step_bound hψ hθ S T hμ h𝓕 τ z h h₀ w
    calc _ = ‖deriv (fun t : ℝ => ψ (symplO S T (lineAt θ τ z t) w)) 0‖ ^ k *
          (‖deriv (fun t : ℝ => ψ (symplO S T (lineAt θ τ z t) w)) 0‖ * ‖thPair μ 𝓕 f (heisO ψ S T w f₀)‖) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ w) (hC₂ w)
end GlobalTheory.RealDecay
