-- Prove2me | Theorems.hex_3b.hex_e5.Thm_SquareMaximality_Dual_CanonicalForestEvents_interiorTau_pos
-- name    : SquareMaximality.Dual.CanonicalForestEvents.interiorTau_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:48.917222+00:00
-- url     : https://prove2.me/theorems/3be5a6fb-505c-570c-b733-a6e9d6773cf0
-- title:
--   Canonical Forest Events: interior Tau pos
-- statement:
--   The Canonical Forest Events construction uses the interior Tau pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L97-L103
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L97-L103

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}

theorem SquareMaximality.Dual.CanonicalForestEvents.interiorTau_pos (d : CanonicalForestEvents A R S) (i) :
    0 < tau (rectangle 0 0 (R + 1) (S + 1) \
      Boundary.canonicalInterior R S A i) := by sorry
