-- Prove2me | solution 1 for Freiman.trunk_join_bindings_09
-- status  : ACCEPTED   (prove)
-- author  : @Marac
-- created : 2026-09-11T21:38:10.309786+00:00
-- url     : https://prove2.me/submissions/2f711562-0e81-4983-a99a-db364691ae79

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic

open Freiman

set_option maxRecDepth 4000

theorem solution (h0 : trunkBindingBatch 9 0 100) (h1 : trunkBindingBatch 9 100 200) (h2 : trunkBindingBatch 9 200 260) :
    ∀ g ∈ (trunkCatalog.states 9).groups, trunkGroupValid trunkCatalog 9 g := by
  intro g hg
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
  have hilt : i < (trunkCatalog.states 9).groups.length := (List.getElem?_eq_some_iff.mp hi).elim (fun h _ => h)
  rcases lt_or_ge i 100 with c0 | c0n
  · exact h0 i (Nat.zero_le _) c0 g hi
  rcases lt_or_ge i 200 with c1 | c1n
  · exact h1 i c0n c1 g hi
  exact h2 i c1n hilt g hi
