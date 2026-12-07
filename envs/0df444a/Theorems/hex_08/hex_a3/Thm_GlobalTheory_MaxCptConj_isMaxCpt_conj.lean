-- Prove2me | Theorems.hex_08.hex_a3.Thm_GlobalTheory_MaxCptConj_isMaxCpt_conj
-- name    : GlobalTheory.MaxCptConj.isMaxCpt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:15.922153+00:00
-- url     : https://prove2.me/theorems/08a3b36b-2912-5556-a20b-b1d8baec3f7a
-- title:
--   Max Cpt Conj: is Max Cpt conj
-- statement:
--   The Max Cpt Conj construction uses the is Max Cpt conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L206-L213

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.MaxCptConj.isMaxCpt_conj (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (h : IsCMExt F E σ) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (hJ : IsHermND σ J) (K₁ K₂ : Subgroup (GAd σ J))
    (h₁ : IsMaxCpt σ J K₁) (h₂ : IsMaxCpt σ J K₂) : ∃ a ∈ infPts σ J, ∀ k, k ∈ K₂ ↔ a * k * a⁻¹ ∈ K₁ := by sorry
