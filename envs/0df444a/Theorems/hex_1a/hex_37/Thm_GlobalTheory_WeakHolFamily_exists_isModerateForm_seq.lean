-- Prove2me | Theorems.hex_1a.hex_37.Thm_GlobalTheory_WeakHolFamily_exists_isModerateForm_seq
-- name    : GlobalTheory.WeakHolFamily.exists_isModerateForm_seq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:15:18.472342+00:00
-- url     : https://prove2.me/theorems/1a374a25-cb3d-5451-80a6-06e2687256b5
-- title:
--   Weak Hol Family: exists is Moderate Form seq
-- statement:
--   The Weak Hol Family construction uses the exists is Moderate Form seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L239-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L239-L252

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.WeakHolFamily.exists_isModerateForm_seq (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : ℕ → GAd σ J)
    (a : lp (fun _ : ℕ => ℂ) 1) :
    ∃ μ, IsModerateForm σ J μ ∧ ∀ f ∈ seqSub l hl g, μ f = ∑' k, a k * wseq l f g k := by sorry
