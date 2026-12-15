-- Prove2me | solution 1 for Erdos111Bridge.hG_le_h
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:03:55.903265+00:00
-- url     : https://prove2.me/submissions/0ed962da-9b89-4368-b6a8-235dfa13c8c4

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge
import Theorems.hex_4c.hex_09.Thm_Erdos111Bridge_bipartizationNumber_le
import Theorems.hex_7b.hex_c6.Thm_Erdos111Bridge_bddAbove_hG_set
import Theorems.hex_e2.hex_76.Thm_Erdos111Bridge_bipartiteDistance_le

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

/-- For `n ≥ 1` the set defining Plasma's `h G n` is bounded above (by `n * n`). -/
theorem bddAbove_h_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
      bipartizationNumber H = k} := by
  obtain ⟨b, hb⟩ := bddAbove_hG_set (G := G) n hn
  refine ⟨b, ?_⟩
  rintro k ⟨H, hfin, hcard, rfl⟩
  exact (bipartizationNumber_le H hfin).trans (hb ⟨H.verts, hcard, rfl⟩)

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : hG G n ≤ h G n := by
  set A := {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}
  by_cases hA : A.Nonempty
  · obtain ⟨S, hS, hk⟩ := Nat.sSup_mem hA (bddAbove_hG_set n hn)
    have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
    have : hG G n = bipartiteDistance (G.induce S) := hk.symm
    rw [this]
    refine (bipartiteDistance_le S hSfin).trans ?_
    exact le_csSup (bddAbove_h_set n hn) ⟨_, hSfin, hS, rfl⟩
  · have : hG G n = 0 := by
      rw [Set.not_nonempty_iff_eq_empty] at hA
      show sSup A = 0
      rw [hA]; exact csSup_empty
    rw [this]
    exact Nat.zero_le _
