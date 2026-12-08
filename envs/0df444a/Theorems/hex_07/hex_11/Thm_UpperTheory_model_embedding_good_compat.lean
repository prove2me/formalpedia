-- Prove2me | Theorems.hex_07.hex_11.Thm_UpperTheory_model_embedding_good_compat
-- name    : UpperTheory.model_embedding_good_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:58:42.589808+00:00
-- url     : https://prove2.me/theorems/07113660-a79e-5182-a760-67c2492adbd4
-- title:
--   Upper Theory: model embedding good compat
-- statement:
--   The Upper Theory construction uses the model embedding good compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ModelEmbeddingGoodCompat.lean#L14-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ModelEmbeddingGoodCompat.lean#L14-L52

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_f0.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_SchrodingerFunctionalEqZero
import Definitions.hex_ce.hex_09.Def_Development_AutomorphicArithmetic_DivisorFrames_ModelEmbeddingGoodCompat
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped Classical

theorem UpperTheory.model_embedding_good_compat :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d n₁ d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
        (M : Model σ X W) (M₁ : Model σ X₁ W₁) (ι : Matrix (Fin n) (Fin n₁) E) (ι' : Matrix (Fin d) (Fin d₁) E)
        (I : Set (Matrix (Fin n) (Fin d) (AE F E))), IsStd B.ψ → M.IsGood B.ψ → M₁.IsGood B.ψ →
        ∀ e, IsEv B M M₁ ι ι' I e → ∀ ei ev, IsLocPart M M₁ e ei ev →
        ∀ l : SInf F (Fin n₁ × Fin d₁) →L[ℂ] ℂ, l ≠ 0 → ∃ f : SInf F (Fin n × Fin d), l (ei f) ≠ 0 := by sorry
