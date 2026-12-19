-- Prove2me | Theorems.hex_0a.hex_32.Thm_UpperTheory_theta_pair_plane_compat
-- name    : UpperTheory.theta_pair_plane_compat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:30:48.753075+00:00
-- url     : https://prove2.me/theorems/0a326a98-11f9-5215-9f0b-e625c79ed417
-- title:
--   Upper Theory: theta pair plane compat
-- statement:
--   The Upper Theory construction uses the theta pair plane compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaPairPlaneCompat.lean#L94-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaPairPlaneCompat.lean#L94-L145

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_39.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationNonvanishing
import Definitions.hex_10.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairThetaIntegralStatement
import Definitions.hex_97.hex_88.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaPairPlaneCompat
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.ConeSmallUnf
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Inverse

theorem UpperTheory.theta_pair_plane_compat :
    GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
                 (n d n₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (M : Model σ X W) (M₂ : Model σ X₁ W) (H : Plane E n n₁) (j₀ j₁ : ℕ)
                 (χX χW : Chr F E) (om : Rep σ X W) (om₂ : Rep σ X₁ W) (r s r₁ s₁ r' s' : ℕ),
                 IsPair B M χX χW om r s r' s' → IsPair B M₂ χX χW om₂ r₁ s₁ r' s' → H.IsAdapted σ B X X₁ j₀ j₁ →
                 ∀ e₁ : Fn F n d →ₗ[ℂ] Fn F n₁ d, IsEv B M M₂ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e₁ →
                 ∀ u ∈ unip σ X H, ∀ (z : Fin n₁ → AE F E) (β : AE F E),
                   mat u⁻¹ *ᵥ incV F H.y = incV F H.y + incM F H.ι *ᵥ z + β • incV F H.x → ∀ (w : Fin d → AE F E), ∀ Ψ ∈ schA F (Fin n × Fin d),
                   e₁ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) w) (om (u, 1) Ψ)) =
                     B.ψ (⅟(2 : AF F) * Algebra.trace (AF F) (AE F E) (β * GlobalTheory.UnipMass.hA σ W.J w w)) •
                       M₂.co.rho B.ψ (Matrix.vecMulVec z w) (e₁ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) w) Ψ)) := by sorry
