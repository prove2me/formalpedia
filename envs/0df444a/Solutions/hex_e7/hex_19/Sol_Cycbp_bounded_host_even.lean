-- Prove2me | solution 1 for Cycbp.bounded_host_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:19:28.382738+00:00
-- url     : https://prove2.me/submissions/db275ff7-02d6-4db5-a99a-03df5b2ad82f

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
import Theorems.hex_e3.hex_07.Thm_Cycbp_proc_succ_eq_top_of_sides
import Theorems.hex_32.hex_d2.Thm_Cycbp_adj_of_odd_path
import Theorems.hex_02.hex_79.Thm_Cycbp_k6_dist3
import Theorems.hex_50.hex_61.Thm_Cycbp_close_pairs_even
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- The graph with the edges `R i — R (i+1)`, `i < j`. -/
def lineGraph (R : ℕ → V) : ℕ → SimpleGraph V
  | 0 => ⊥
  | j + 1 => lineGraph R j ⊔ edge (R j) (R (j + 1))

theorem lineGraph_adj_mem {R : ℕ → V} :
    ∀ (j : ℕ) {a b : V}, (lineGraph R j).Adj a b → ∃ i, i ≤ j ∧ R i = b
  | 0, _, _, h => absurd h (by simp [lineGraph])
  | j + 1, a, b, h => by
    rcases (sup_adj _ _ _ _).mp h with h | h
    · obtain ⟨i, hi, e⟩ := lineGraph_adj_mem j h
      exact ⟨i, by omega, e⟩
    · rw [edge_adj] at h
      rcases h.1 with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨j + 1, le_refl _, e.symm⟩
      · exact ⟨j, by omega, e.symm⟩

theorem reachable_imp {G : SimpleGraph V} {a b : V} (h : G.Reachable a b) :
    a = b ∨ ∃ w, G.Adj w b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | cons hadj q ih =>
    rcases ih with rfl | hw
    · exact Or.inr ⟨_, hadj⟩
    · exact Or.inr hw

theorem lineGraph_isAcyclic {R : ℕ → V} {N : ℕ}
    (hinj : ∀ i j, i ≤ N → j ≤ N → R i = R j → i = j) :
    ∀ j, j ≤ N → (lineGraph R j).IsAcyclic
  | 0, _ => isAcyclic_bot
  | j + 1, hj => by
    refine IsAcyclic.sup_edge_of_not_reachable (fun hr => ?_)
      (lineGraph_isAcyclic hinj j (by omega))
    rcases reachable_imp hr with e | ⟨w, hw⟩
    · have := hinj _ _ (by omega) (by omega) e
      omega
    · obtain ⟨i, hi, e⟩ := lineGraph_adj_mem j hw
      have := hinj _ _ (by omega) (by omega) e
      omega

theorem lineGraph_le {H : SimpleGraph V} {R : ℕ → V} {k : ℕ} {a b : V}
    (hR : IsPathFn H k R a b) : ∀ j, j + 1 ≤ k → lineGraph R j ≤ H
  | 0, _ => bot_le
  | j + 1, hj => sup_le (lineGraph_le hR j (by omega)) (by
      intro x y hxy
      rw [edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR.adj j (by omega)
      · exact (hR.adj j (by omega)).symm)

theorem lineGraph_adj {R : ℕ → V} {N : ℕ} (hinj : ∀ i j, i ≤ N → j ≤ N → R i = R j → i = j) :
    ∀ j i, i < j → j ≤ N → (lineGraph R j).Adj (R i) (R (i + 1))
  | 0, _, hi, _ => absurd hi (by omega)
  | j + 1, i, hi, hj => by
    refine (sup_adj _ _ _ _).mpr ?_
    by_cases hij : i < j
    · exact Or.inl (lineGraph_adj hinj j i hij (by omega))
    · obtain rfl : i = j := by omega
      refine Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, fun e => ?_⟩)
      have := hinj _ _ (by omega) (by omega) e
      omega

/-- A connected graph has a spanning tree that contains a given `k`-path. -/
theorem exists_tree_through {H : SimpleGraph V} (hconn : H.Connected) {k : ℕ} {R : ℕ → V}
    {a b : V} (hR : IsPathFn H k R a b) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ IsPathFn T k R a b := by
  have hpos := hR.pos
  have hinj : ∀ i j, i ≤ k - 1 → j ≤ k - 1 → R i = R j → i = j := fun i j hi hj e =>
    hR.inj i j (by omega) (by omega) e
  obtain ⟨T, hLT, hTH, hT⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic
    (lineGraph_le hR (k - 1) (by omega)) (lineGraph_isAcyclic hinj (k - 1) (le_refl _))
  exact ⟨T, hTH, hT, ⟨hR.pos, hR.start, hR.stop,
    fun i hi => hLT (lineGraph_adj hinj (k - 1) i (by omega) (le_refl _)), hR.inj⟩⟩

theorem odd_length_iff_ne {G : SimpleGraph V} (c : G.Coloring Bool) {x y : V} (p : G.Walk x y) :
    Odd p.length ↔ c x ≠ c y := by
  rw [c.odd_length_iff_not_congr p]
  cases c x <;> cases c y <;> simp

/-- `D_ρ = (k-1)^(ρ-2) · ((k-1)² + 4(k-1) - 3)/2`. -/
def Dbd (k ρ : ℕ) : ℕ := (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)

/-- Proposition BIP, with the close pairs as a hypothesis: in a connected graph `T` with a proper
2-colouring and at most `D_ρ + 1` vertices, if every pair joined by a path of `T` with an odd number
`< k - 1` of edges is an edge of `T_ρ`, then every pair with different colours is. -/
theorem adj_of_sides {k : ℕ} (hk : 4 ≤ k) (heven : Even k) [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) (c : T.Coloring Bool) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hcard : Fintype.card V ≤ Dbd k ρ + 1)
    (hclose : ∀ x y (p : T.Walk x y), p.IsPath → Odd p.length → p.length < k - 1 →
      (proc k T ρ).Adj x y)
    {x y : V} (hxy : c x ≠ c y) : (proc k T ρ).Adj x y := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath x y
  have hodd : Odd p.length := (odd_length_iff_ne c p).mpr hxy
  by_cases hlt : p.length < k - 1
  · exact hclose x y p hp hodd hlt
  · obtain ⟨u, hu⟩ := HasKPath.exists_isPathFn (G := T) (k := p.length + 1) ⟨p, hp, rfl⟩
    have hlen := hp.length_lt
    unfold Dbd at hcard
    exact adj_of_odd_path hk heven hu (Nat.odd_iff.mp hodd) (by omega) hρ (by omega)

/-- Corollary C, with the close pairs as a hypothesis. Let `k ≥ 6` be even and `H` a connected graph
with a `k`-path and at most `D_ρ + 1` vertices, `ρ ≥ 2`. If in every spanning tree through that
`k`-path the pairs joined by a tree path with an odd number `< k - 1` of edges are edges after `ρ`
rounds of the process on the tree, then: every proper 2-colouring of `H` has all its bichromatic
pairs joined after `ρ` rounds, and if `H` is not bipartite it is complete after `ρ + 1` rounds. -/
theorem bip_or_complete {k : ℕ} (hk : 6 ≤ k) (heven : Even k) [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hcard : Fintype.card V ≤ Dbd k ρ + 1)
    (hclose : ∀ T : SimpleGraph V, T ≤ H → T.IsTree → IsPathFn T k R a b →
      ∀ x y (p : T.Walk x y), p.IsPath → Odd p.length → p.length < k - 1 → (proc k T ρ).Adj x y) :
    (∀ cH : H.Coloring Bool, ∀ x y, cH x ≠ cH y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) := by
  obtain ⟨T, hTH, hT, hRT⟩ := exists_tree_through hconn hR
  obtain ⟨c2⟩ := hT.colorable_two
  let c : T.Coloring Bool := T.recolorOfEquiv finTwoEquiv c2
  have hTfull : ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y := fun x y hxy =>
    proc_le_proc hTH ρ (adj_of_sides (by omega) heven hT.connected c hρ hcard
      (hclose T hTH hT hRT) hxy)
  refine ⟨fun cH x y hxy => ?_, fun hnb => ?_⟩
  · refine hTfull x y ?_
    obtain ⟨p, -⟩ := hT.connected.exists_isPath x y
    let cH' : T.Coloring Bool := Coloring.mk (fun v => cH v) (fun h => cH.valid (hTH h))
    exact (odd_length_iff_ne c p).mp ((odd_length_iff_ne cH' p).mpr hxy)
  · have hex : ∃ u v, H.Adj u v ∧ c u = c v := by
      by_contra hno
      have cH : H.Coloring Bool :=
        Coloring.mk (fun v => c v) (fun {u v} h heq => hno ⟨u, v, h, heq⟩)
      have := cH.colorable
      rw [Fintype.card_bool] at this
      exact hnb this
    obtain ⟨u, v, huv, hcuv⟩ := hex
    exact proc_succ_eq_top_of_sides hk heven (fun v => c v) hR
      (fun i hi => c.valid (hRT.adj i hi)) huv hcuv hρ hTfull

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem isPathFn_getVert {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) {k : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ p.length + 1) : IsPathFn G k p.getVert x (p.getVert (k - 1)) :=
  ⟨hk, p.getVert_zero, rfl, fun i hi => p.adj_getVert_succ (by omega), fun i j hi hj e => by
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e⟩

/-- The statement about close pairs in trees that Theorem S' and Corollary C take as input: in every
tree of order at least `k + 1` with a `k`-path, two vertices joined by a tree path with an odd
number `< k - 1` of edges are adjacent after `ρ` rounds of the process on the tree. -/
def ClosePairs.{v} (k ρ : ℕ) : Prop :=
  ∀ (W : Type v) [Fintype W] (T : SimpleGraph W), T.IsTree → k + 1 ≤ Fintype.card W →
    (∃ (R : ℕ → W) (a b : W), IsPathFn T k R a b) → ∀ (x y : W) (p : T.Walk x y), p.IsPath →
      Odd p.length → p.length < k - 1 → (proc k T ρ).Adj x y

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- **Close pairs at `k = 6`**: in a tree with a 6-path and at least 7 vertices, every pair joined
by an odd path of length less than 5 is an edge after 3 rounds. -/
theorem closePairs_six : ClosePairs.{u} 6 3 := by
  intro W _ T hT hcard hR x y p hp hodd hlen
  obtain ⟨R, a, b, hR⟩ := hR
  have ho := Nat.odd_iff.mp hodd
  rcases (by omega : p.length = 1 ∨ p.length = 3) with hl | hl
  · exact le_proc 6 T 3 (Walk.adj_of_length_eq_one hl)
  · have hg := isPathFn_getVert p hp (k := 4) (by omega) (by omega)
    have := k6_dist3 hT hcard hR hg
    rwa [p.getVert_zero, show p.getVert 3 = y by rw [← hl]; exact p.getVert_length] at this

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- The close pairs by any round `ρ ≥ κ_k` (`κ_6 = 3`, `κ_k = max(⌊k/4⌋ + 2, ⌈⌊k/4⌋/2⌉ + 3)` for
`k ≥ 8`), as a `ClosePairs` statement. -/
theorem closePairs_kappa {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ) : ClosePairs.{u} k ρ := by
  intro W _ T hT hcard hR x y p hp hodd hlen
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · exact proc_mono 6 T hρ3 (closePairs_six W T hT hcard hR x y p hp hodd hlen)
  · obtain ⟨R, a, b, hR⟩ := hR
    exact proc_mono k T (hρ h8) (close_pairs_even hk heven hT hcard hR p hp hodd hlen)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Corollary C (hosts of bounded order).** Let `k ≥ 6` be even, `ρ ≥ κ_k`, and `H` connected
with a `k`-path and `k + 1 ≤ |V(H)| ≤ D_ρ + 1`, `D_ρ = (k-1)^{ρ-2} ((k-1)² + 4(k-1) - 3)/2`. Then
every pair of vertices with different colours in a proper 2-colouring of `H` is an edge of `H_ρ`,
and if `H` is not bipartite then `H_{ρ+1}` is complete. -/
theorem solution [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {H : SimpleGraph V}
    (hconn : H.Connected) {R : ℕ → V} {a b : V} (hR : IsPathFn H k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    (hcard : k + 1 ≤ Fintype.card V)
    (hcard' : Fintype.card V ≤ (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2) + 1) :
    (∀ c : H.Coloring Bool, ∀ x y, c x ≠ c y → (proc k H ρ).Adj x y) ∧
      (¬ H.Colorable 2 → proc k H (ρ + 1) = ⊤) :=
  bip_or_complete hk heven hconn hR (by omega) hcard'
    (fun T _ hT hRT x y p hp hodd hlen =>
      closePairs_kappa hk heven hρ3 hρ V T hT hcard ⟨R, a, b, hRT⟩ x y p hp hodd hlen)
