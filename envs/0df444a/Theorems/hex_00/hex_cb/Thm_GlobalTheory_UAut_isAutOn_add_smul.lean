-- Prove2me | Theorems.hex_00.hex_cb.Thm_GlobalTheory_UAut_isAutOn_add_smul
-- name    : GlobalTheory.UAut.isAutOn_add_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:58:02.912244+00:00
-- url     : https://prove2.me/theorems/00cb224c-656e-5a38-b105-a8008f4fdea0
-- title:
--   UAut: is Aut On add smul
-- statement:
--   The UAut construction uses the is Aut On add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfIsSm.lean#L94-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOfIsSm.lean#L94-L140

import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.isAutOn_add_smul : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (H K : Subgroup (GAd σ J)) (φ ψ : GAd σ J → ℂ) (a : ℂ), IsAutOn σ J H K φ → IsAutOn σ J H K ψ →
    IsAutOn σ J H K (φ + ψ) ∧ IsAutOn σ J H K (a • φ) := by sorry
