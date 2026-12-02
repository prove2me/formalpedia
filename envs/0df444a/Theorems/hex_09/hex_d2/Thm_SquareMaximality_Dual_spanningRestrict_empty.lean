-- Prove2me | Theorems.hex_09.hex_d2.Thm_SquareMaximality_Dual_spanningRestrict_empty
-- name    : SquareMaximality.Dual.spanningRestrict_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:06.300162+00:00
-- url     : https://prove2.me/theorems/09d23b43-a431-51b0-a4f2-74a9c9a64a09
-- title:
--   Dual: spanning Restrict empty
-- statement:
--   The Dual construction uses the spanning Restrict empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L204-L208
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L204-L208

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.spanningRestrict_empty
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    spanningRestrict G ∅ = ⊥ := by sorry
