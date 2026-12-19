-- Prove2me | Theorems.hex_43.hex_f4.Thm_GlobalTheory_ThKIso_constTerm_iso
-- name    : GlobalTheory.ThKIso.constTerm_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:39:51.130481+00:00
-- url     : https://prove2.me/theorems/43f46158-3496-5d90-a81c-2adb6f0e1d2b
-- title:
--   Th KIso: const Term iso
-- statement:
--   The Th KIso construction uses the const Term iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestriction.lean#L19-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestriction.lean#L19-L87

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationEquivariantStatement
import Definitions.hex_15.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesawStatement
import Definitions.hex_14.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestrictionStatement
import Definitions.hex_ed.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationNonvanishingStatement
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationInductionStatement
import Definitions.hex_18.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLeviStatement
import Definitions.hex_5c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestriction
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThKIso

theorem GlobalTheory.ThKIso.constTerm_iso : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ → ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ → ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ W₁), H.IsAdapted σ B X X₁ j₀ j₁ → M₂.IsGood B.ψ →
    ∀ e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁, IsEv B M M₂ H.ι H'.ι (isoA H H') e → ∃ C : ℂ, C ≠ 0 ∧ ∀ (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ → μ 𝓕 = 1 →
      ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ ξ : Fin n → E, ξ ≠ 0 → form σ X.J ξ ξ = 0 → ∀ γ ∈ ratU σ X.J, mat γ *ᵥ incV F ξ = incV F H.x →
        ∫ u in 𝓕, thetaSum F (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) (om (1, u.1) Ψ))) ∂μ = C * thetaSum F (e (M.co.rho B.ψ (shiftA H H' 1) (om (γ, 1) Ψ))) := by sorry
