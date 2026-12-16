-- Prove2me | Theorems.hex_23.hex_7e.Thm_GlobalTheory_ThKExpandY_lin_of_summable
-- name    : GlobalTheory.ThKExpandY.lin_of_summable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:09:45.825723+00:00
-- url     : https://prove2.me/theorems/237ea5d8-ce45-550b-8ff0-e8b4339f1155
-- title:
--   Th KExpand Y: lin of summable
-- statement:
--   The Th KExpand Y construction uses the lin of summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L159-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L159-L180

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_b8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairDecompositionStatement
import Definitions.hex_29.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneIntertwiningIntegralStatement
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneLocalFunctionalIdentityStatement
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDimension
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
noncomputable section
open GlobalTheory GlobalTheory.ThKExpandY

theorem GlobalTheory.ThKExpandY.lin_of_summable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {ι : Type} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (he : ∀ Φ ∈ schA F (Fin n × Fin d), e Φ ∈ schA F (Fin n₁ × Fin d₁))
    (u : ι → Matrix (Fin n) (Fin d) (AE F E))
    (hs : ∀ Ψ ∈ schA F (Fin n × Fin d), Summable fun w => thetaSum F (e (M.co.rho ψ (u w) Ψ))) :
    (∀ Ψ ∈ schA F (Fin n × Fin d), ∀ Ψ' ∈ schA F (Fin n × Fin d),
      (∑' w, thetaSum F (e (M.co.rho ψ (u w) (Ψ + Ψ')))) =
        (∑' w, thetaSum F (e (M.co.rho ψ (u w) Ψ))) + ∑' w, thetaSum F (e (M.co.rho ψ (u w) Ψ'))) ∧
    ∀ c : ℂ, ∀ Ψ : Fn F n d,
      (∑' w, thetaSum F (e (M.co.rho ψ (u w) (c • Ψ)))) = c * ∑' w, thetaSum F (e (M.co.rho ψ (u w) Ψ)) := by sorry
