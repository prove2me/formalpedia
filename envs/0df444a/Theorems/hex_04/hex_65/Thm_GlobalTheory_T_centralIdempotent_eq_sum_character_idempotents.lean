-- Prove2me | Theorems.hex_04.hex_65.Thm_GlobalTheory_T_centralIdempotent_eq_sum_character_idempotents
-- name    : GlobalTheory.T.centralIdempotent_eq_sum_character_idempotents
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:18:02.910092+00:00
-- url     : https://prove2.me/theorems/0465a2da-1f84-4e89-8cac-b8312776f2c5
-- title:
--   T: central Idempotent eq sum character idempotents
-- statement:
--   The T construction uses the central Idempotent eq sum character idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotentsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotentsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotents
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_50.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centralIdempotent_eq_sum_character_idempotents : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] (A : Finset (G → ℂ)) (e : MonoidAlgebra ℂ G), (∀ ψ ∈ A, ψ 1 ≠ 0) → (∀ g : G, ∑ ψ ∈ A, ψ 1 * ψ g = if g = 1 then (Fintype.card G : ℂ) else 0) → (∀ ψ ∈ A, ∀ x : G, ψ 1 * ∑ g, e.coeff g * ψ (g * x) = (∑ g, e.coeff g * ψ g) * ψ x) → e * e = e → e = idemOf (A.filter fun ψ => ∑ g, e.coeff g * ψ g = ψ 1) := by sorry
