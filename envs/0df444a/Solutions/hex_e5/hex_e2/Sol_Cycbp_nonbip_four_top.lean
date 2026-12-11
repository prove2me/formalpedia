-- Prove2me | solution 1 for Cycbp.nonbip_four_top
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:36:41.538756+00:00
-- url     : https://prove2.me/submissions/31c2b921-a0b4-4e96-9491-d305f75b8f4c

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn
import Theorems.hex_ac.hex_99.Thm_Cycbp_exists_odd_walkFn
import Theorems.hex_5f.hex_8f.Thm_Cycbp_adj_of_oddWalk_four
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

universe u

variable {V : Type u}

/-- A walk function gives a `SimpleGraph.Walk` of the same length. -/
theorem WalkFn.exists_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (h : WalkFn G L u) :
    ∃ w : G.Walk (u 0) (u L), w.length = L := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) u L 0 (fun t ht => by simpa using h t ht)
  have hl : w.length = L := by
    have := congrArg List.length hw
    rw [SimpleGraph.Walk.length_support] at this
    simpa using this
  exact ⟨w.copy rfl (by simp), by simpa using hl⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **K4.2(b) (non-bipartite hosts).** A connected graph on `m` vertices that is not 2-colourable
is complete after `⌈log₃(2m - 4)⌉` rounds of the `C_4`-process. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) : proc 4 G (Nat.clog 3 (2 * Fintype.card V - 4)) = ⊤ := by
  ext x y
  rw [top_adj]
  refine ⟨fun h => (proc 4 G _).ne_of_adj h, fun hxy => ?_⟩
  obtain ⟨L, u, hodd, hwalk, h0, hL⟩ := exists_odd_walkFn hconn hnb x y
  obtain ⟨w, hw⟩ := hwalk.exists_walk
  subst h0 hL
  exact adj_of_oddWalk_four G _ _ hxy w (by rw [hw]; exact hodd) _
    (Nat.le_pow_clog (by norm_num) _)
