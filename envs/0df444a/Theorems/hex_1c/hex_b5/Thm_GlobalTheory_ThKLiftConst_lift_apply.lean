-- Prove2me | Theorems.hex_1c.hex_b5.Thm_GlobalTheory_ThKLiftConst_lift_apply
-- name    : GlobalTheory.ThKLiftConst.lift_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:41.422761+00:00
-- url     : https://prove2.me/theorems/1cb5c1bb-f812-54e5-8f66-c7b2ce2bb7c8
-- title:
--   Th KLift Const: lift apply
-- statement:
--   The Th KLift Const construction uses the lift apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftApply.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftApply.lean#L19-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftApply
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
open GlobalTheory GlobalTheory.ThKLiftConst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKLiftConst.lift_apply {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (f : UA σ W.J → ℂ)
    (Φ₁ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J)) (g : UA σ X.J) :
    lift om f Φ₁ μ 𝓕 g = ∫ h in 𝓕, f h * (starRingEnd ℂ) (theta om Φ₁ g h) ∂μ := by sorry
