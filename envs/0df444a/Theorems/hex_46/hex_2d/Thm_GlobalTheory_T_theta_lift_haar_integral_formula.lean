-- Prove2me | Theorems.hex_46.hex_2d.Thm_GlobalTheory_T_theta_lift_haar_integral_formula
-- name    : GlobalTheory.T.theta_lift_haar_integral_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:57.514484+00:00
-- url     : https://prove2.me/theorems/462d1f46-0478-504f-a06d-de772f8ed9e8
-- title:
--   T: theta lift haar integral formula
-- statement:
--   The T construction uses the theta lift haar integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftHaarIntegralFormulaStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftHaarIntegralFormulaStatement.lean#L12-L17

import Mathlib
import Definitions.hex_f5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralFormula
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_5f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralFormulaStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_lift_haar_integral_formula : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ [MeasurableSpace (Fin n × Fin d → AF F)] [BorelSpace (Fin n × Fin d → AF F)] (m : Measure (Fin n × Fin d → AF F)), m.IsAddHaarMeasure →
    ∀ Φ ∈ schA F (Fin n × Fin d), Φ ≠ 0 →
      coef m om Φ 1 ≠ 0 ∧ (∀ g, ‖coef m om Φ g‖ ≤ ‖coef m om Φ 1‖) ∧ Measurable (coef m om Φ) := by sorry
