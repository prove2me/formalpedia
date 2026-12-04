-- Prove2me | solution 1 for GalazkaWdowicka2026.weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:57:10.68027+00:00
-- url     : https://prove2.me/submissions/a5a09afc-9dc3-4545-8081-b008e6245142

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

open Finset GalazkaWdowicka2026

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (b : V → ℕ) (M : Finset (Sym2 V)) (hM : IsBMatching H b M)
    (X : Finset V) : M.card ≤ fcostB H b X := by
  classical
  obtain ⟨hsub, hdeg⟩ := hM
  have hsplit : M ⊆ X.biUnion (fun v => M.filter (fun e => v ∈ e)) ∪ uncovered H X := by
    intro e he
    by_cases h : ∃ v ∈ X, v ∈ e
    · obtain ⟨v, hv, hve⟩ := h
      exact mem_union_left _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨he, hve⟩⟩)
    · push Not at h
      refine mem_union_right _ (mem_filter.2 ⟨hsub he, fun v hv hvX => h v hvX hv⟩)
  calc M.card ≤ (X.biUnion (fun v => M.filter (fun e => v ∈ e)) ∪ uncovered H X).card :=
        card_le_card hsplit
    _ ≤ (X.biUnion (fun v => M.filter (fun e => v ∈ e))).card + (uncovered H X).card :=
        card_union_le _ _
    _ ≤ ∑ v ∈ X, (M.filter (fun e => v ∈ e)).card + (uncovered H X).card :=
        Nat.add_le_add_right card_biUnion_le _
    _ ≤ fcostB H b X := Nat.add_le_add_right (sum_le_sum fun v _ => hdeg v) _
