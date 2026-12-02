-- Prove2me | Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
-- name    : SquareMaximality.Dual.mem_canonicalInteriorPrimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:23.443276+00:00
-- url     : https://prove2.me/theorems/2b9438f9-f58f-541c-abb1-e8881376a67a
-- title:
--   Dual: mem canonical Interior Primal
-- statement:
--   The Dual construction uses the mem canonical Interior Primal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L58-L66
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L58-L66

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.mem_canonicalInteriorPrimal
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ canonicalInteriorPrimal R S A i ↔
      finPoint p ∈ Boundary.interiorComponent R S
        (Boundary.canonicalVacancies R S A)
        ((Boundary.canonicalInteriorEquiv R S A).symm i) := by sorry
