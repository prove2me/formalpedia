-- Prove2me | solution 1 for Ilic2026.zhang_wu_conj5
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:59:37.817758+00:00
-- url     : https://prove2.me/submissions/57237a21-a254-45fb-a043-ebaf1f577e87

import Theorems.hex_18.hex_ea.Thm_Ilic2026_line_graph_theorem
import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.GGen

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma dg_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [dg_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.natCast_card_filter]

lemma sum_darts_prod [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) :
    ∑ d : G.Dart, F d.fst d.snd = ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if G.Adj v w then F v w else 0),
    ← Finset.sum_filter]
  have himg : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
      = Finset.univ.image (Dart.toProd : G.Dart → V × V) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [himg, Finset.sum_image (fun x _ y _ h => Dart.toProd_injective h)]

lemma sum_darts_edge2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ d : G.Dart, F d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => F d.fst d.snd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp only [Dart.symm_mk, Prod.swap_prod_mk, Sym2.lift_mk]
    rw [hF v u]
    ring

lemma sum_edges_eq_half [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet}
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = 1 / 2 * ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  classical
  have h1 := sum_darts_edge2 G F hF
  have h2 := sum_darts_prod G F
  rw [← h2, h1, ← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul]
  congr!


end Ilic2026.GGen

open SimpleGraph

namespace Ilic2026.Conj5

open Ilic2026 Ilic2026.GGen

variable {V : Type*}

lemma ncard_nbr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  have h : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
    rw [← Set.ncard_coe_finset (G.neighborFinset v), coe_neighborFinset]
  rw [h, card_neighborFinset_eq_degree]

/-- An isomorphism preserves the real-valued degree. -/
lemma dg_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    dg G v = dg H (φ v) := by
  unfold dg
  congr 1
  exact Nat.card_congr (φ.mapNeighborSet v)

/-- A copy of the cycle `C_n` (`n ≥ 3`) in a 2-regular graph on `n` vertices is an
isomorphism. -/
lemma iso_of_copy (m : ℕ) (G : SimpleGraph (Fin (m + 3))) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 2) (f : Copy (cycleGraph (m + 3)) G) :
    Nonempty (G ≃g cycleGraph (m + 3)) := by
  have hinj : Function.Injective f.toHom := f.injective
  have hnb : ∀ a : Fin (m + 3),
      f.toHom '' ((cycleGraph (m + 3)).neighborSet a) = G.neighborSet (f.toHom a) := by
    intro a
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨b, hb, rfl⟩
      exact f.toHom.map_adj hb
    · rw [Set.ncard_image_of_injective _ hinj, ncard_nbr, ncard_nbr, hreg,
        cycleGraph_degree_three_le]
    · exact Set.toFinite _
  have hreflect : ∀ a b : Fin (m + 3), G.Adj (f.toHom a) (f.toHom b) →
      (cycleGraph (m + 3)).Adj a b := by
    intro a b h
    have hmem : f.toHom b ∈ G.neighborSet (f.toHom a) := h
    rw [← hnb a] at hmem
    obtain ⟨b', hb', hbb'⟩ := hmem
    rw [hinj hbb'] at hb'
    exact hb'
  have hbij : Function.Bijective f.toHom := ⟨hinj, Finite.surjective_of_injective hinj⟩
  let ψ : cycleGraph (m + 3) ≃g G :=
    ⟨Equiv.ofBijective f.toHom hbij, fun {a b} => ⟨hreflect a b, fun h => f.toHom.map_adj h⟩⟩
  exact ⟨ψ.symm⟩

/-- A connected 2-regular graph on `n ≥ 3` vertices has a Hamiltonian cycle. -/
lemma exists_cycle (m : ℕ) (G : SimpleGraph (Fin (m + 3))) [DecidableRel G.Adj]
    (hc : G.Connected) (hreg : ∀ v, G.degree v = 2) :
    ∃ (v : Fin (m + 3)) (p : G.Walk v v), p.IsCycle ∧ p.length = m + 3 := by
  have hcyc : G.IsCycles := by
    intro v _
    rw [ncard_nbr, hreg]
  have hn : (G.neighborSet (0 : Fin (m + 3))).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [ncard_nbr, hreg]
    norm_num
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := G.connectedComponentMk 0) (v := 0) ConnectedComponent.connectedComponentMk_mem hn
  refine ⟨0, p, hp, ?_⟩
  have hall : ∀ w : Fin (m + 3), w ∈ p.support.tail := by
    intro w
    have hw : w ∈ p.toSubgraph.verts := by
      rw [hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hc.preconnected w 0
    rw [Walk.mem_verts_toSubgraph, ← p.cons_tail_support, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Walk.end_mem_tail_support hp.not_nil
    · exact hw
  have hcard : p.support.tail.toFinset.card = m + 3 := by
    have : p.support.tail.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support] at hcard
  omega

end Ilic2026.Conj5

open Ilic2026 Ilic2026.GGen Ilic2026.Conj5

theorem solution : ZhangWuConj5 := by
  intro n G hn hc hδ
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hδ' : ∀ v, 2 ≤ G.degree v := fun v => by
    have := hδ v
    rw [dg_eq_degree] at this
    exact_mod_cast this
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := Ilic2026.line_graph_theorem G hδ'
  refine ⟨by linarith, ?_⟩
  rw [h6]
  constructor
  · intro hreg
    obtain ⟨v, p, hp, hlen⟩ := exists_cycle m G hc hreg
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega)).mpr ⟨v, p, hp, hlen⟩
    exact iso_of_copy m G hreg f
  · rintro ⟨φ⟩ v
    have h := dg_iso φ v
    rw [dg_eq_degree, dg_eq_degree, cycleGraph_degree_three_le] at h
    exact_mod_cast h
