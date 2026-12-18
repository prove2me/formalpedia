-- Prove2me | solution 1 for GlobalTheory.ConeComm.pair_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:54:59.598538+00:00
-- url     : https://prove2.me/submissions/ec7226ea-23db-4973-b427-d53b5b561c60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasureStatement
import Definitions.hex_56.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegralStatement
import Definitions.hex_c8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerEvalConfigFirstStatement
import Definitions.hex_77.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEqStatement
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProductStatement
import Definitions.hex_18.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHaarEigenUnfolding
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_66.Thm_GlobalTheory_T_configuration_stabiliser_integral
import Theorems.hex_d3.hex_04.Thm_GlobalTheory_T_haar_stabilizer_eval_config_first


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
open GlobalTheory GlobalTheory.ConeComm
namespace GlobalTheory.ConeComm
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      ∀ φ ∈ schA F (Fin b × Fin (b + a')), ∀ μY : @Measure (Fin b × Fin (b + a') → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μY →
      ∫ y, cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) Ψ y * starRingEnd ℂ (φ y) ∂μY =
        ∫ k, ∫ l, (∫ y, e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ)) y * starRingEnd ℂ (φ y) ∂μY) * (X.ν l : ℂ) *
          ((absE F E l : ℝ) : ℂ) ^ ((b + 2 - a') / 2) ∂μ ∂μK := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hC e he K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Ψ hΨ φ hφ μY hμY
  exact GlobalTheory.T.haar_stabilizer_eval_config_first hKP F E σ B b a' G G₁ H H' hC e he K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Ψ hΨ φ hφ μY hμY
    (GlobalTheory.T.configuration_stabiliser_integral hKP F E σ B b a' G G₁ H H' hC e he K μK μ hK hμK hμ X om om' om₁ om₁' hT hT₁ Ψ hΨ φ hφ μY hμY)
end GlobalTheory.ConeComm
