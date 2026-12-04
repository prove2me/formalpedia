-- Prove2me | Theorems.hex_3b.hex_78.Thm_GlobalTheory_exists_algEquiv_comp_of_normal_rat
-- name    : GlobalTheory.exists_algEquiv_comp_of_normal_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:24.272507+00:00
-- url     : https://prove2.me/theorems/3b7863df-6f35-5edd-8fa1-bd0757f68ec9
-- title:
--   Global Theory: exists alg Equiv comp of normal rat
-- statement:
--   The Global Theory construction uses the exists alg Equiv comp of normal rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisIndexTwoCmConjugation.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisIndexTwoCmConjugation.lean#L7-L13

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_44.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.exists_algEquiv_comp_of_normal_rat {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K]
    [Normal ℚ E] (φ ψ : E →+* K) : ∃ g : E ≃ₐ[ℚ] E, ∀ x, ψ x = φ (g x) := by sorry
