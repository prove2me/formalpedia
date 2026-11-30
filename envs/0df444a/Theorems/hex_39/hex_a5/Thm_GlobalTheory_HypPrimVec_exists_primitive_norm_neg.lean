-- Prove2me | Theorems.hex_39.hex_a5.Thm_GlobalTheory_HypPrimVec_exists_primitive_norm_neg
-- name    : GlobalTheory.HypPrimVec.exists_primitive_norm_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:29.494482+00:00
-- url     : https://prove2.me/theorems/39a5797b-cb7c-4839-9157-a9882313ce35
-- title:
--   Hyp Prim Vec: exists primitive norm neg
-- statement:
--   The Hyp Prim Vec construction uses the exists primitive norm neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L32-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L32-L144

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
import Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.HypPrimVec

theorem GlobalTheory.HypPrimVec.exists_primitive_norm_neg : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E], CMData F E → ∀ (S : HSpace E) (Λ : Submodule (𝓞 E) S.V), Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ → (∃ x : 𝓞 E, (x : E) + star (x : E) = 1) → ∀ (e f : S.V) (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), c ≠ 0 → S.hT e e = 0 → S.hT f f = 0 → S.hT e f = 1 → (∀ x ∈ c, x • e ∈ Λ) → (∀ y ∈ Λ, S.hT f y ∈ c) → ∀ T : ℕ, T ≠ 0 → ∃ z : S.V, z ∈ Submodule.span E {e, f} ∧ z ∈ Λ ∧ S.hT z z = -((T : ℕ) : E) ∧ ∀ γ : E, γ • z ∈ Λ → ∃ o : 𝓞 E, (o : E) = γ := by sorry
