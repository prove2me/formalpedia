-- Prove2me | Theorems.hex_1f.hex_f5.Thm_GlobalTheory_MixedPtDecay_exists_mixed
-- name    : GlobalTheory.MixedPtDecay.exists_mixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:04.449374+00:00
-- url     : https://prove2.me/theorems/1ff56774-914d-56fb-80d3-9c7c90bebf78
-- title:
--   Mixed Pt Decay: exists mixed
-- statement:
--   The Mixed Pt Decay construction uses the exists mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairInduction.lean#L81-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairInduction.lean#L81-L228

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestriction
import Definitions.hex_f7.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqNormLeOfSmul
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzThetaDistributionSumNeZero
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModel
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplit
import Definitions.hex_b5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalsLagrangian
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecompositionOfPair
import Definitions.hex_9f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairInduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.MixedPtDecay

theorem GlobalTheory.MixedPtDecay.exists_mixed : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (d₂ : ℕ) (H : Plane E n d₂), (d₂ + 2 = n ∧ form σ X.J H.x H.x = 0 ∧ form σ X.J H.y H.y = 0 ∧ form σ X.J H.x H.y = 1 ∧
        (∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
    ∀ (V₁ : Spc F E d₂) (M₁ : Model σ V₁ W) (e : Fn F n d →ₗ[ℂ] Fn F d₂ d),
      V₁.J = H.ιᵀ * X.J * H.ι.map σ → M₁.IsGood B.ψ → IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
      ∃ (M' : Model σ X W) (om' : Rep σ X W) (T : Fn F n d →ₗ[ℂ] Fn F n d) (c : ℝ) (j : Fin d₂ × Fin d → Fin n × Fin d)
        (a : (Fin d → E) →ₗ[F] (Fin n × Fin d → F)), IsPair B M' χX χW om' r s r' s' ∧ 0 ≤ c ∧ Function.Injective j ∧
        Function.Injective a ∧ (∀ w k, a w (j k) = 0) ∧ ∀ Ψ ∈ schA F (Fin n × Fin d), T Ψ ∈ schA F (Fin n × Fin d) ∧
          (∀ x, T (om x Ψ) = om' x (T Ψ)) ∧ ∀ (w : Fin d → E) (y : Fin d₂ × Fin d → AF F),
            ‖e (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) Ψ) y‖ =
              c * ‖T Ψ (Function.extend j y 0 + fun k => algebraMap F (AF F) (a w k))‖ := by sorry
