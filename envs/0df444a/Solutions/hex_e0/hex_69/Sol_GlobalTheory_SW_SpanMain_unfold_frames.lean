-- Prove2me | solution 1 for GlobalTheory.SW.SpanMain.unfold_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:32:17.807282+00:00
-- url     : https://prove2.me/submissions/d6c8772c-773b-4c40-acaa-99eefcfeea04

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
import Theorems.hex_f2.hex_c2.Thm_GlobalTheory_SW_SpanMain_unfold_span
import Theorems.hex_2f.hex_f7.Thm_GlobalTheory_SW_SpanMain_countable_gl
import Theorems.hex_2e.hex_12.Thm_GlobalTheory_SW_SpanMain_sFinite_frame
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_SW_LatFrame_exists_fundamentalDomain
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution (Δ : Subgroup (GL (Fin r) E)) (𝓛 : Set (Lt E r)) (hun : ∀ γ ∈ Δ, IsUn X γ)
    (hlat : ∀ L ∈ 𝓛, L.FG ∧ Submodule.span E (L : Set (Fin r → E)) = ⊤)
    (hstab : ∀ γ ∈ Δ, ∀ L ∈ 𝓛, mapL γ L ∈ 𝓛) (S : Set (Frame X.Ψ r)) (hmeas : MeasurableSet S)
    (hsub : S ⊆ X.dom)
    (hmp : ∀ γ ∈ Δ, MeasurePreserving (lact γ : Frame X.Ψ r → Frame X.Ψ r)
      (volume.restrict S) (volume.restrict S))
    (A J : Type) [Fintype J] (T : Set A) (f : A → Lt E r → Frame X.Ψ r → ℂ)
    (hf : ∀ a ∈ T, ∀ L ∈ 𝓛, Integrable (f a L) (volume.restrict S))
    (hs : ∀ a ∈ T, Summable fun L : 𝓛 => ∫ y in S, ‖f a L y‖)
    (e : J → A → ℂ) (t : J → Lt E r → Frame X.Ψ r → ℂ)
    (hk : ∀ a ∈ T, ∀ L ∈ 𝓛, ∀ y ∈ S,
      ∑' γ : Δ, f a (mapL γ L) (lact γ y) = ∑ j, e j a * t j L y) :
    ∃ (m : ℕ) (k : Fin m → J) (b : Fin m → ℂ), ∀ a ∈ T,
      ∑' L : 𝓛, ∫ y in S, f a L y = ∑ j, b j * e (k j) a := by
  obtain ⟨hcount, hmul, hone, D, hD, hD'⟩ :=
    LatFrame.exists_fundamentalDomain E r X Δ 𝓛 hun hlat hstab
  have : Countable 𝓛 := hcount.to_subtype
  have : Countable (GL (Fin r) E) := countable_gl
  have := sFinite_frame X
  letI : MulAction Δ 𝓛 :=
    { smul := fun γ L => ⟨mapL γ L, hstab γ γ.2 L L.2⟩
      one_smul := fun L => Subtype.ext (hone _)
      mul_smul := fun γ γ' L => Subtype.ext (hmul _ _ _) }
  have hae : ∀ᵐ y ∂(volume.restrict S), y ∈ S := ae_restrict_mem hmeas
  exact @unfold_span Δ 𝓛 (Frame X.Ψ r) A J _ _ _ MeasureSpace.toMeasurableSpace _ (frameAct X Δ) _
    (volume.restrict S) _ (fun γ => hmp γ γ.2) (fun L => D L) (fun L => (hD L).1)
    (fun L => hae.mono fun y hy => hD' L L.2 y (hsub hy)) T (fun a L => f a L)
    (fun a ha L => hf a ha L L.2) hs e (fun j L => t j L)
    (fun a ha L => hae.mono fun y hy => hk a ha L L.2 y hy)
end GlobalTheory.SW.SpanMain
