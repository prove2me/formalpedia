-- Prove2me | Theorems.hex_37.hex_e5.Thm_Hypergraph_incidenceMatrix_apply
-- name    : Hypergraph.incidenceMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:48:36.945529+00:00
-- url     : https://prove2.me/theorems/37e59d73-3a6f-5de5-8f46-c8786631421b
-- title:
--   Hypergraph: incidence Matrix apply
-- statement:
--   The Hypergraph construction uses the incidence Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L43-L45
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L43-L45

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
open Classical

theorem Hypergraph.incidenceMatrix_apply (hV : V(H).Finite) (e : (edgeSet_finite hV).toFinset)
    (x : hV.toFinset) :
    H.incidenceMatrix hV e x = if (x : α) ∈ (e : Set α) then 1 else 0 := by sorry
