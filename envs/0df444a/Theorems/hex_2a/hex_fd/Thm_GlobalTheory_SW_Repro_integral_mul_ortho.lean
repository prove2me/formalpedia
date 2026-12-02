-- Prove2me | Theorems.hex_2a.hex_fd.Thm_GlobalTheory_SW_Repro_integral_mul_ortho
-- name    : GlobalTheory.SW.Repro.integral_mul_ortho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:12:52.637365+00:00
-- url     : https://prove2.me/theorems/2afdfcad-045b-55b5-82ee-195a8b7a040a
-- title:
--   Repro: integral mul ortho
-- statement:
--   The Repro construction uses the integral mul ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L162-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L162-L260

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_72.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlabStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighestStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Repro
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.Repro.integral_mul_ortho (la : Wt X.Ψ r) {x₀ : Frame X.Ψ r}
    (hx₀ : ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x₀ τ) = sgnM X) (hx₀' : x₀ ∈ X.dom)
    {S : Set (Frame X.Ψ r)} (hS : IsOpen S) (hSU : S ⊆ X.dom)
    (hu : ∀ u, X.IsUnitaryC u → MeasurePreserving (X.lmulC u) volume volume ∧
      (∀ x, X.lmulC u x ∈ S ↔ x ∈ S) ∧ ∀ x, X.lmulC u x ∈ X.dom ↔ x ∈ X.dom)
    (κ : Frame X.Ψ r → Frame X.Ψ r → ℂ)
    (hinv : ∀ u, X.IsUnitaryC u → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom,
      κ (X.lmulC u x₁) (X.lmulC u x₂) = κ x₁ x₂)
    (hsym : ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, κ x₂ x₁ = conj (κ x₁ x₂))
    (hhol : ∀ x₂ ∈ X.dom, DifferentiableOn ℂ (fun x₁ => κ x₁ x₂) X.dom ∧
      ∀ x₁ ∈ X.dom, ∀ b ∈ Bor X.Ψ r, κ (rmul x₁ b) x₂ = bchar la b * κ x₁ x₂)
    (hint : IntegrableOn (κ x₀) S volume) (F : Frame X.Ψ r → ℂ)
    (hF : DifferentiableOn ℂ F X.dom)
    (hB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, F (rmul x b) = bchar la b * F x)
    (C : ℝ) (hC : ∀ x ∈ S, ‖F x‖ ≤ C) :
    (∫ x in S, κ x₀ x * F x) * κ x₀ x₀ = (∫ x in S, κ x₀ x * κ x x₀) * F x₀ := by sorry
