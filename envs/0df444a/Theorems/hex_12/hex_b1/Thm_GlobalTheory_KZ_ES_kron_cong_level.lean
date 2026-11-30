-- Prove2me | Theorems.hex_12.hex_b1.Thm_GlobalTheory_KZ_ES_kron_cong_level
-- name    : GlobalTheory.KZ.ES.kron_cong_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:34.947284+00:00
-- url     : https://prove2.me/theorems/12b1bf0d-cf7f-5235-aff9-d41ac6f0d64d
-- title:
--   ES: kron cong level
-- statement:
--   The ES construction uses the kron cong level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KroneckerCongruenceModularFunctionTowerLevel.lean#L86-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KroneckerCongruenceModularFunctionTowerLevel.lean#L86-L136

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NqSubGalSmall
import Definitions.hex_bb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceFrobeniusDiagStatement
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvdStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveQuotientLevelPrimeToStatement
import Definitions.hex_e9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.kron_cong_level : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s → ∀ W : ValuationSubring X.K, Dom X V W → ∀ (k : ℕ) (f : X.K), f ≠ 0 → Lev X (M₀ * l ^ k) f → (∃ c : Ω, W.valuation (algebraMap Ω X.K c * Nq X (M₀ * l ^ k) q f / X.gal s f - 1) < 1) ∧ ∃ c : Ω, W.valuation (algebraMap Ω X.K c * X.sl (toGQ !![(q : ℤ), 0; 0, 1]) f / (X.gal s.symm f) ^ q - 1) < 1 := by sorry
