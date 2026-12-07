-- Prove2me | Theorems.hex_1f.hex_98.Thm_UpperTheory_local_theta_partition_triple_alt
-- name    : UpperTheory.local_theta_partition_triple_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:44.318863+00:00
-- url     : https://prove2.me/theorems/1f989ec1-5237-5365-8d80-2e357efe78f7
-- title:
--   Upper Theory: local theta partition triple alt
-- statement:
--   The Upper Theory construction uses the local theta partition triple alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalThetaPartitionTripleAlt.lean#L177-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalThetaPartitionTripleAlt.lean#L177-L207

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_6d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationIsoBTriplePairStatement
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2b.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTripleAlt
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_ThK_Inhab_pairV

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

theorem UpperTheory.local_theta_partition_triple_alt :
    GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
                 (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
                 ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', GlobalTheory.ThK.LemF.IsLocPart G.M' G₁.M' e' ei' ev' →
                 ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F), ∀ k ∈ UAt σ G.V' (evFin F v), ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
                   ∀ (y : Fin (b + 2) → Fv F v ⊗[F] E) (s : Fv F v ⊗[F] E),
                   evS B G.M' v (ev' v) H H' (locOp v (om' (k, 1)) (locOp v (G.M'.co.rho B.ψ (partFin v (yAt H' v y))) φ)) s =
                     evS B G.M' v (ev' v) H H' (locOp v (om' (k, 1)) φ) (s + pairV σ G.V'.J v (atV v (mat k⁻¹ *ᵥ incV F H.x)) y) := by sorry
