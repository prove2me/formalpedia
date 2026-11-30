-- Prove2me | Theorems.hex_29.hex_de.Thm_UpperTheory_V_B5_mem_span_orderTwoRelation_iff_coords_eq_zero
-- name    : UpperTheory.V.B5.mem_span_orderTwoRelation_iff_coords_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:15:33.846825+00:00
-- url     : https://prove2.me/theorems/29de4dab-e51d-585d-b10b-6c99dd6e261c
-- title:
--   B5: mem span order Two Relation iff coords eq zero
-- statement:
--   The B5 construction uses the mem span order Two Relation iff coords eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemSpanOrderTwoRelationIffCoordsEqZero.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemSpanOrderTwoRelationIffCoordsEqZero.lean#L31-L57

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_08.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemSpanOrderTwoRelationIffCoordsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.mem_span_orderTwoRelation_iff_coords_eq_zero :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ w : MonoidAlgebra A Γ, w ∈ Ideal.span {rel A c ε} ↔ coord c ε w = 0 := by sorry
