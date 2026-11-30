-- Prove2me | Theorems.hex_44.hex_ed.Thm_Komlos_exists_sign_forall_abs_finsum_le
-- name    : Komlos.exists_sign_forall_abs_finsum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:04.301288+00:00
-- url     : https://prove2.me/theorems/44eda37b-5c56-4512-a45f-ff6143954e41
-- title:
--   Komlos: exists sign forall abs finsum le
-- statement:
--   The Beck–Fiala conjecture, with constant `36`: if every vertex of a hypergraph with
--   finitely many vertices lies in at most `t` edges, then some two-colouring of the vertices gives
--   every edge discrepancy at most `36 * √t`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Solution.lean#L25-L29
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Solution.lean#L25-L29

import Definitions.hex_5c.hex_17.Def_Komlos
import Definitions.hex_45.hex_65.Def_Komlos_Solution
set_option autoImplicit true
open Hypergraph
open Komlos

theorem Komlos.exists_sign_forall_abs_finsum_le {α : Type*} {H : Hypergraph α} {t : ℕ}
    (hV : V(H).Finite) (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    ∃ χ : α → ℝ, (∀ x, χ x = 1 ∨ χ x = -1) ∧
      ∀ e ∈ E(H), |∑ᶠ x ∈ e, χ x| ≤ 36 * Real.sqrt t := by sorry
