-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a261491
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:57:57.588157+00:00
-- url     : https://prove2.me/submissions/8e587c61-a1d7-4fa1-b8f1-4011546c2cd7

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_b4.hex_11.Def_Sublemma_Defs_oeis_a261491

set_option autoImplicit false

open Sublemma.Defs.oeis_a261491
open Problem

private theorem perimeter_even (S : Finset Cell) : Even (perimeter S) := by
  classical
  let edges := (S ×ˢ S).filter (fun e => Adjacent e.1 e.2)

  let up : Cell × Cell → Prop := fun (x, y) => x.1 + x.2 < y.1 + y.2
  have swap : (edges.filter up).card = (edges.filter fun e => ¬ up e).card := by
    apply Finset.card_equiv (Equiv.prodComm Cell Cell)
    rintro ⟨x, y⟩
    simp only [edges, Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply,
      Prod.swap_prod_mk, up]
    unfold Adjacent
    constructor <;> rintro ⟨⟨⟨hx, hy⟩, ha⟩, hd⟩ <;>
      exact ⟨⟨⟨hy, hx⟩, by omega⟩, by omega⟩
  have total := Finset.card_filter_add_card_filter_not (s := edges) up
  change Even (4 * S.card - edges.card)
  rw [Nat.even_iff]
  omega

theorem solution : ¬ (∀ n : Nat, 1 ≤ n →
      IsMinimumPerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : Real) - 4)))) := by
  intro h
  specialize h 3 (by decide)
  have hceil : Nat.ceil (2 + Real.sqrt (8 * (3 : Real) - 4)) = 7 := by
    have lo : 4 < Real.sqrt 20 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hi : Real.sqrt 20 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    apply (Nat.ceil_eq_iff (by decide)).2
    norm_num
    constructor <;> linarith
  rw [Nat.cast_ofNat, hceil] at h
  obtain ⟨S, _, _, hp, _⟩ := h
  have he := perimeter_even S
  rw [hp, Nat.even_iff] at he
  contradiction
