-- Prove2me | solution 1 for GlobalTheory.SW.SpanMain.bound_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:32:16.551257+00:00
-- url     : https://prove2.me/submissions/5a0c46e0-40d6-4b02-872f-7c9746a6c318

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlab
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeOperatorCoefficients
import Definitions.hex_e1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFundamentalDomain
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Definitions.hex_c4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
import Theorems.hex_d8.hex_d2.Thm_GlobalTheory_SW_SpanMain_pnorm_of_gram
import Theorems.hex_65.hex_62.Thm_GlobalTheory_SW_SpanMain_norm_bchar_le
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.SpanMain
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.SpanMain
theorem _root_.solution (la : Wt X.Ψ r) (S : Set (Frame X.Ψ r)) (K B : ℝ)
    (hd : ∀ x : Frame X.Ψ r, (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X) → x ∈ X.dom)
    (hK : ∀ x ∈ S, ∃ x' : Frame X.Ψ r, (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x' τ) = sgnM X) ∧
      ∃ b ∈ Bor X.Ψ r, x = rmul x' b ∧ ∀ τ i j, ‖b τ i j‖ ≤ K ∧ ‖(b τ i i)⁻¹‖ ≤ K) :
    ∃ B' : ℝ, ∀ F : Frame X.Ψ r → ℂ,
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, F (rmul x b) = bchar la b * F x) →
      (∀ x ∈ X.dom, X.pnorm la F x ≤ B) → ∀ x ∈ S, ‖F x‖ ≤ B' := by
  refine ⟨(∏ τ, ∏ i, K ^ (la τ i).natAbs) * B, fun F h1 h2 x hx => ?_⟩
  obtain ⟨x', hx', b, hb, rfl, hbK⟩ := hK x hx
  have h3 := norm_bchar_le la K fun τ i => hbK τ i i
  rw [h1 x' (hd _ hx') b hb, norm_mul]
  refine mul_le_mul h3 ?_ (norm_nonneg _) ((norm_nonneg _).trans h3)
  rw [← pnorm_of_gram X la _ hx']
  exact h2 x' (hd _ hx')
end GlobalTheory.SW.SpanMain
