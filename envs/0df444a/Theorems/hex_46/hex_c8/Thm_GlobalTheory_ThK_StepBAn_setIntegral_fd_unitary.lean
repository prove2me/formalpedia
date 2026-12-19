-- Prove2me | Theorems.hex_46.hex_c8.Thm_GlobalTheory_ThK_StepBAn_setIntegral_fd_unitary
-- name    : GlobalTheory.ThK.StepBAn.setIntegral_fd_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:24:39.734909+00:00
-- url     : https://prove2.me/theorems/46c84e9c-9201-5633-b074-113ff4481277
-- title:
--   Step BAn: set Integral fd unitary
-- statement:
--   The Step BAn construction uses the set Integral fd unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompatibility.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompatibility.lean#L119-L126

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationConstantStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBConstantTermThetaLiftStatement
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibility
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.StepBAn
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.StepBAn.setIntegral_fd_unitary {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (μ μ₀ : Measure (UA σ J)) [μ.IsHaarMeasure]
    [μ₀.IsHaarMeasure] (𝓕 𝓕₀ : Set (UA σ J)) (h𝓕 : IsFundamentalDomain (ratU σ J) 𝓕 μ)
    (h𝓕₀ : IsFundamentalDomain (ratU σ J) 𝓕₀ μ₀) (g : UA σ J → ℂ) (hg : ∀ γ ∈ ratU σ J, ∀ x, g (γ * x) = g x) :
    ∃ c : ℝ, ∫ x in 𝓕, g x ∂μ = c • ∫ x in 𝓕₀, g x ∂μ₀ := by sorry
