-- Prove2me | solution 1 for GlobalTheory.T.levi_haar_stabilizer_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:29.26348+00:00
-- url     : https://prove2.me/submissions/66690a39-d76a-4dce-b9ad-d9a22a820485

import Mathlib
import Definitions.hex_06.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviHaarStabilizerMeasure
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviHaarStabilizerMeasureStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_cc.hex_fe.Thm_GlobalTheory_IwasawaAdapted_iwasawa_formula_adapted
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (μX : Measure (UA σ X.J)) (μ₁ : Measure (UA σ X₁.J)), μX.IsHaarMeasure → μ₁.IsHaarMeasure → ∀ (K : Subgroup (UA σ X.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab (X := X) B K → μK.IsHaarMeasure → μ.IsHaarMeasure → ∀ m : (AE F E)ˣ → UA σ X₁.J → UA σ X.J, (∀ l g₀, IsLevi (W₁ := X₁) H l g₀ (m l g₀)) → ∃ (μN : Measure (unip σ X H)) (c : ℝ≥0∞), μN.IsHaarMeasure ∧ c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : UA σ X.J → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂μX = c * ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ u, φ (u.1 * m l g₀ * k.1) * ENNReal.ofReal ((absE F E l : ℝ) ^ (1 - (n : ℝ))) ∂μN ∂μ₁ ∂μ ∂μK := by
  first | exact @GlobalTheory.IwasawaAdapted.iwasawa_formula_adapted | exact GlobalTheory.IwasawaAdapted.iwasawa_formula_adapted | (intros; apply GlobalTheory.IwasawaAdapted.iwasawa_formula_adapted <;> assumption)
end _root_.GlobalTheory.T
