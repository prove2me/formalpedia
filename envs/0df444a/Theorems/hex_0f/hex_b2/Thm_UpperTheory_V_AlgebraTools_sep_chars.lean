-- Prove2me | Theorems.hex_0f.hex_b2.Thm_UpperTheory_V_AlgebraTools_sep_chars
-- name    : UpperTheory.V.AlgebraTools.sep_chars
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:55.762796+00:00
-- url     : https://prove2.me/theorems/0fb2c34c-1111-5eaf-9dee-303183c306d8
-- title:
--   Algebra Tools: sep chars
-- statement:
--   The Algebra Tools construction uses the sep chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SepChars.lean#L5-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SepChars.lean#L5-L51

import Mathlib
import Definitions.hex_43.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SepChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.sep_chars :
    ∀ {R Γ : Type} [CommRing R] [IsLocalRing R] [Monoid Γ] {n : ℕ} (ψ : Fin n → Γ →* R), (n : Cardinal) ≤ Cardinal.mk (ResidueField R) → Function.Injective (fun i => (residue R : R →* ResidueField R).comp (ψ i)) → ∃ z : MonoidAlgebra R Γ, ∀ i j, i ≠ j → IsUnit (MonoidAlgebra.lift R R Γ (ψ i) z - MonoidAlgebra.lift R R Γ (ψ j) z) := by sorry
