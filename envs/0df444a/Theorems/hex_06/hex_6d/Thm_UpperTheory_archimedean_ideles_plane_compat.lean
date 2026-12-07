-- Prove2me | Theorems.hex_06.hex_6d.Thm_UpperTheory_archimedean_ideles_plane_compat
-- name    : UpperTheory.archimedean_ideles_plane_compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:56:11.784485+00:00
-- url     : https://prove2.me/theorems/066d04f2-e5e6-5d6f-a9f8-6b9197bcc61a
-- title:
--   Upper Theory: archimedean ideles plane compat
-- statement:
--   The Upper Theory construction uses the archimedean ideles plane compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanIdelesPlaneCompat.lean#L95-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanIdelesPlaneCompat.lean#L95-L207

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_da.hex_3f.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanIdelesPlaneCompat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem UpperTheory.archimedean_ideles_plane_compat :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ r s r₁ s₁ i₀ i₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁),
        B.IsGood σ → X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ →
        ∀ k ∈ KInf σ X B.emb, ∀ t ∈ idelesAt E (evI F),
        (∀ i w, piInf (B.emb w) (t : AE F E) * piInf (B.emb w) ((mat k⁻¹ *ᵥ incV F H.x) i) = piInf (B.emb w) (incV F H.x i)) →
        ∃ g₀ ∈ UAt σ X₁ (evI F), IsLevi (W₁ := X₁) H t g₀ k := by sorry
