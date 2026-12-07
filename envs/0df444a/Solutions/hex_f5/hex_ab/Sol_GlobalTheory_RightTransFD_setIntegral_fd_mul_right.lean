-- Prove2me | solution 1 for GlobalTheory.RightTransFD.setIntegral_fd_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:02.453693+00:00
-- url     : https://prove2.me/submissions/0e5c4e15-b97e-45d4-9722-47607dd34d9d

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomain
import Theorems.hex_86.hex_3b.Thm_GlobalTheory_RightTransFD_isMulRightInvariant_skewND
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_72.hex_78.Thm_GlobalTheory_ThetaCplV_integrableOn_mul_right
import Theorems.hex_e5.hex_f0.Thm_GlobalTheory_ThetaCplV_setIntegral_mul_right
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RightTransFD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.RightTransFD
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (m : ℕ) (JY : Matrix (Fin m) (Fin m) E), (∀ i j, σ (JY j i) = -JY i j) → JY.det ≠ 0 → ∀ (μ : Measure (UA σ JY)) (𝓕 : Set (UA σ JY)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ JY) 𝓕 μ → ∀ F₁ : UA σ JY → ℂ, (∀ γ ∈ ratU σ JY, ∀ h, F₁ (γ * h) = F₁ h) → ∀ x : UA σ JY, (IntegrableOn F₁ 𝓕 μ → IntegrableOn (fun h => F₁ (h * x)) 𝓕 μ) ∧ ∫ h in 𝓕, F₁ (h * x) ∂μ = ∫ h in 𝓕, F₁ h ∂μ := by
  intro F E _ _ _ _ _ σ hcm m JY hJ hd μ 𝓕 hμ h𝓕 F₁ hF₁ x
  obtain ⟨_, _, _, _⟩ := GlobalTheory.UnipCT.topFacts σ JY
  haveI : BorelSpace (UA σ JY) := ⟨rfl⟩
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_skewND hcm JY hJ hd μ
  haveI : Countable (ratU σ JY) := GlobalTheory.UnipCT.countable_ratU (σ := σ) JY
  exact ⟨fun hi => GlobalTheory.ThetaCplV.integrableOn_mul_right h𝓕 F₁ hF₁ hi x,
    GlobalTheory.ThetaCplV.setIntegral_mul_right h𝓕 F₁ hF₁ x⟩
end GlobalTheory.RightTransFD
