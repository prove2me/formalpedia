-- Prove2me | solution 1 for FactorialHypergraph.rootCount_eq_one_add_chi5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:21.329125+00:00
-- url     : https://prove2.me/submissions/43632259-60ef-46a6-a983-96369bc99425

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Theorems.hex_9e.hex_a1.Thm_FactorialHypergraph_rootCount_eq_card_rootsMod
import Theorems.hex_75.hex_4c.Thm_FactorialHypergraph_legendreSym_five_eq_chi5
import Theorems.hex_a2.hex_bb.Thm_FactorialHypergraph_card_rootsMod_eq_one_add_chi


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) :
    (rootCount p : ℝ) = 1 + chi5 p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [show rootCount 2 = 0 by decide]
    norm_num [chi5]
  · haveI : Fact p.Prime := ⟨hp⟩
    have h := card_rootsMod_eq_one_add_chi p hp2
    have hR : (((rootsMod p).card : ℤ) : ℝ) = ((1 + legendreSym 5 p : ℤ) : ℝ) := by
      exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) h
    rw [rootCount_eq_card_rootsMod p]
    push_cast at hR ⊢
    rw [hR, legendreSym_five_eq_chi5 p]
end FactorialHypergraph
