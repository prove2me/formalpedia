-- Prove2me | Theorems.hex_2a.hex_c8.Thm_GlobalTheory_WeakHolFamily_word_holomorphic_and_uniform
-- name    : GlobalTheory.WeakHolFamily.word_holomorphic_and_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:27.61948+00:00
-- url     : https://prove2.me/theorems/2ac81f5c-e23b-5f11-9c26-d15bb13e3ed4
-- title:
--   Weak Hol Family: word holomorphic and uniform
-- statement:
--   The Weak Hol Family construction uses the word holomorphic and uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L258-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L258-L294

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily

theorem GlobalTheory.WeakHolFamily.word_holomorphic_and_uniform :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
      (J : Matrix (Fin n) (Fin n) E) (H : ℂ → GAd σ J → ℂ) (U D : Set ℂ), IsOpen U → IsCompact D → D ⊆ U →
      (∀ s ∈ U, IsSmoothModerate σ J (H s)) →
      (∀ μ, IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H s)) U) →
      ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
        (∀ g, DifferentiableOn ℂ (fun s => l.foldr lineDer (H s) g) U) ∧
        ∃ (N : ℕ) (C : ℝ), ∀ s ∈ D, ∀ g, ‖l.foldr lineDer (H s) g‖ ≤ C * (height σ J g : ℝ) ^ N := by sorry
