-- Prove2me | Theorems.hex_34.hex_d8.Thm_GlobalTheory_UAut_Model_foldr_char
-- name    : GlobalTheory.UAut.Model.foldr_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:58:34.76797+00:00
-- url     : https://prove2.me/theorems/34d8c709-02c6-51f0-a66a-916ab5c9ce71
-- title:
--   Model: foldr char
-- statement:
--   The Model construction uses the foldr char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L16-L26

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.Model.foldr_char {φ : GAd σ J → ℂ} (hφ : ∀ g h, φ (g * h) = φ g * φ h) (l : List (ℝ → GAd σ J)) :
    ∃ c : ℂ, l.foldr lineDer φ = c • φ := by sorry
