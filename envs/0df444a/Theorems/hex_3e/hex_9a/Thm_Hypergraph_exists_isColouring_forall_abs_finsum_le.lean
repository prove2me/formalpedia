-- Prove2me | Theorems.hex_3e.hex_9a.Thm_Hypergraph_exists_isColouring_forall_abs_finsum_le
-- name    : Hypergraph.exists_isColouring_forall_abs_finsum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:54:02.471113+00:00
-- url     : https://prove2.me/theorems/3e9a5e83-ad6d-472e-bede-76aca31018b5
-- title:
--   Hypergraph: exists is Colouring forall abs finsum le
-- statement:
--   The Beck–Fiala conjecture, colouring form: if every vertex of a hypergraph lies in at
--   most `t` edges, then some colouring of the vertices gives every edge discrepancy at most
--   `36 * √t`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L74-L94
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L74-L94

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}

theorem Hypergraph.exists_isColouring_forall_abs_finsum_le {t : ℕ} (hV : V(H).Finite)
    (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    ∃ χ : α → ℝ, IsColouring χ ∧ ∀ e ∈ E(H), |∑ᶠ x ∈ e, χ x| ≤ 36 * Real.sqrt t := by sorry
