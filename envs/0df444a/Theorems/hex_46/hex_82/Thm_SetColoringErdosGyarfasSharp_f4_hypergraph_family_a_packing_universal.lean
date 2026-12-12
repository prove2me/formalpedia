-- Prove2me | Theorems.hex_46.hex_82.Thm_SetColoringErdosGyarfasSharp_f4_hypergraph_family_a_packing_universal
-- name    : SetColoringErdosGyarfasSharp.f4_hypergraph_family_a_packing_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:35:10.577438+00:00
-- url     : https://prove2.me/theorems/468299fa-4159-5c90-8448-24bfcf147d9d
-- title:
--   F4 hypergraph family a packing universal: Theorem 32 (Universal Fin n Hypergraph Upper Bound for Family A: F^(4)(n; 4d+3, d+1) <= floor(n/4)):
-- statement:
--   Theorem 32 (Universal Fin n Hypergraph Upper Bound for Family A: F^(4)(n; 4d+3, d+1) <= floor(n/4)):
--       For ALL d >= 1, ALL n >= 4d + 3, and EVERY 4-uniform hypergraph H (as a list of 4-subsets of Fin n)
--       such that every (d + 1)-sublist S of distinct hyperedges (drawn by strictly increasing indices)
--       has unionCardFin S > 4*d + 3, we have |H| <= n / 4 directly on Fin n!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SetColoringErdosGyarfasSharp.f4_hypergraph_family_a_packing_universal` from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L3344-L3538

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.f4_hypergraph_family_a_packing_universal {n d : Nat} (hd : 1 ≤ d) (hn : 4 * d + 3 ≤ n)
    (H : List (Fin n → Bool))
    (h4 : ∀ e, e ∈ H → countFin n e = 4)
    (hforb : ∀ (idxs : List Nat), idxs.length = d + 1 →
      (∀ x, x ∈ idxs → x < H.length) →
      (∀ a b (ha : a < idxs.length) (hb : b < idxs.length), a < b → idxs[a] ≠ idxs[b]) →
      4 * d + 3 < unionCardFin (idxs.map (fun k => H.getD k (fun _ => false)))) :
    H.length ≤ n / 4 := by sorry
