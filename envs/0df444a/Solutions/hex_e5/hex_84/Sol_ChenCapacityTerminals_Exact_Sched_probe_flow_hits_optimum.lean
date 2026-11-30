-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.probe_flow_hits_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:48.343931+00:00
-- url     : https://prove2.me/submissions/635e97b9-dec2-4b3a-b99d-63fab1867db5

import Theorems.hex_0c.hex_37.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_min_cut

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (T : Finset ℕ) (hT : T ⊆ G.vertices \ {r})
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y) :
    -- every probe r-to-t, t ∈ T, has value at least λ ...
    (∀ t ∈ T, ∀ X, PairSide G r t X → cut G S ≤ cut G X) ∧
    -- ... and if some probed terminal lies in S, its single fixed-pair flow returns a shore
    -- that is a global rooted optimum
    ((T ∩ S).Nonempty → ∃ t ∈ T, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ cut G X = cut G S ∧ ∀ Y, RootSide G r Y → cut G X ≤ cut G Y) := by
  refine ⟨fun t _ X hX => hSopt X hX.1, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨htT, htS⟩ := mem_inter.mp ht
  have htV : t ∈ G.vertices := (mem_sdiff.mp (hT htT)).1
  have hrt : r ≠ t := fun h => (mem_sdiff.mp (hT htT)).2 (mem_singleton.mpr h.symm)
  obtain ⟨val, g, X, hbd, hcons, hval, hX, hcutX, hmin⟩ :=
    Oracle.pair_max_flow_min_cut G hV hloop r t hr htV hrt
  have hle : cut G X ≤ cut G S := hcutX ▸ hmin S ⟨hS, htS⟩
  have hge : cut G S ≤ cut G X := hSopt X hX.1
  refine ⟨t, htT, g, X, hbd, hcons, by rw [hval, hcutX], ⟨hX, fun Y hY => hcutX ▸ hmin Y hY⟩,
    le_antisymm hle hge, fun Y hY => hle.trans (hSopt Y hY)⟩
