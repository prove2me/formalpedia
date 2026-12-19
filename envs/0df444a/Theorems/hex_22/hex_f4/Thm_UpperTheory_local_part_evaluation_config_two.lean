-- Prove2me | Theorems.hex_22.hex_f4.Thm_UpperTheory_local_part_evaluation_config_two
-- name    : UpperTheory.local_part_evaluation_config_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:04:27.012677+00:00
-- url     : https://prove2.me/theorems/22f4f7d0-9e2d-545a-a554-59234e77c6d4
-- title:
--   Upper Theory: local part evaluation config two
-- statement:
--   The Upper Theory construction uses the local part evaluation config two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalPartEvaluationConfigTwo.lean#L59-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalPartEvaluationConfigTwo.lean#L59-L124

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_2b.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTripleAlt
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitaryStabilizerLiftsToSmallerSpace
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_bb.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigTwo
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.local_part_evaluation_config_two :
    GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
                 (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
                 ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', GlobalTheory.ThK.LemF.IsLocPart G.M' G₁.M' e' ei' ev' →
                 ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F), ∀ l : ((Fin b × Fin (a + b) → Fv F v) → ℂ) →ₗ[ℂ] ℂ,
                   (∀ g₀ ∈ UAt σ G₁.V' (evFin F v), ∀ ψ ∈ SB (Fin b × Fin (a + b) → Fv F v), l (locOp v (om₁' (g₀, 1)) ψ) = l ψ) →
                   ∀ k ∈ UAt σ G.V' (evFin F v), ∀ t : (AE F E)ˣ, mat k *ᵥ incV F H.x = (t : AE F E) • incV F H.x →
                   ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v), ∀ s : Fv F v ⊗[F] E,
                   l (evS B G.M' v (ev' v) H H' (locOp v (om' (k, 1)) φ) s) =
                     GlobalTheory.ThK.LemF.fac X.ν (((a + (b + 2) : ℕ) : ℝ) / 2) t * l (evS B G.M' v (ev' v) H H' φ (compFin F E v (t : AE F E) * s)) := by sorry
