-- Prove2me | solution 1 for GlobalTheory.IterBochner.integral_eq_four_of_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:50:04.459495+00:00
-- url     : https://prove2.me/submissions/0e8e370e-9330-417e-b0ea-1760c8915ae9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
theorem _root_.solution {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ)
    (P₁ P₂ P₃ P₄ N : X → ENNReal) (h₁ : Measurable P₁) (h₂ : Measurable P₂) (h₃ : Measurable P₃) (h₄ : Measurable P₄)
    (l₁ : P₁ ≤ N) (l₂ : P₂ ≤ N) (l₃ : P₃ ≤ N) (l₄ : P₄ ≤ N) (hN : ∫⁻ x, N x ∂μ < ⊤)
    (hG : ∀ᵐ x ∂μ, G x = (((P₁ x).toReal - (P₂ x).toReal : ℝ) : ℂ) + (((P₃ x).toReal - (P₄ x).toReal : ℝ) : ℂ) * Complex.I) :
    ∫ x, G x ∂μ = (((∫⁻ x, P₁ x ∂μ).toReal - (∫⁻ x, P₂ x ∂μ).toReal : ℝ) : ℂ) +
      (((∫⁻ x, P₃ x ∂μ).toReal - (∫⁻ x, P₄ x ∂μ).toReal : ℝ) : ℂ) * Complex.I := by
  have fin : ∀ P : X → ENNReal, P ≤ N → ∫⁻ x, P x ∂μ ≠ ⊤ := fun P hP =>
    ((lintegral_mono fun x => hP x).trans_lt hN).ne
  have int : ∀ P : X → ENNReal, Measurable P → P ≤ N → Integrable (fun x => (P x).toReal) μ := fun P hm hP =>
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (fin P hP)
  have itg : ∀ P : X → ENNReal, Measurable P → P ≤ N → ∫ x, (P x).toReal ∂μ = (∫⁻ x, P x ∂μ).toReal := fun P hm hP =>
    integral_toReal hm.aemeasurable (ae_lt_top hm (fin P hP))
  rw [integral_congr_ae hG]
  have i12 : Integrable (fun x => ((((P₁ x).toReal - (P₂ x).toReal : ℝ)) : ℂ)) μ :=
    ((int _ h₁ l₁).sub (int _ h₂ l₂)).ofReal (𝕜 := ℂ)
  have i34 : Integrable (fun x => ((((P₃ x).toReal - (P₄ x).toReal : ℝ)) : ℂ) * Complex.I) μ :=
    (((int _ h₃ l₃).sub (int _ h₄ l₄)).ofReal (𝕜 := ℂ)).mul_const Complex.I
  rw [integral_add i12 i34, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub (int _ h₁ l₁) (int _ h₂ l₂), integral_sub (int _ h₃ l₃) (int _ h₄ l₄), itg _ h₁ l₁, itg _ h₂ l₂,
    itg _ h₃ l₃, itg _ h₄ l₄]
end GlobalTheory.IterBochner
