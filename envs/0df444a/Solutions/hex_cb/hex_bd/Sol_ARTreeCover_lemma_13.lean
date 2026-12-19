-- Prove2me | solution 1 for ARTreeCover.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:56.663068+00:00
-- url     : https://prove2.me/submissions/e8e3f162-0b89-4d90-a053-0705b164c2e0

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_2a.hex_31.Def_ARTreeCover_IsForestCover
import Definitions.hex_3d.hex_87.Def_ARTreeCover_IsHSTCover
import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover

open scoped ENNReal
open ARTreeCover

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

private theorem route_ball [Fintype V] {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) : Route G Set.univ a b r := by
  apply route_min G _ hr
  simpa [WGraph.distIn, WGraph.dist] using h

end Routes

section Forests
open SimpleGraph
variable {V : Type}

private def arrows {β : Type} [LinearOrder β] (p : V → V) (r : V → β) : SimpleGraph V where
  Adj x y := (p x = y ∧ r y < r x) ∨ (p y = x ∧ r x < r y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by simp at h⟩

private theorem arrows_acyclic {β : Type} [LinearOrder β] (p : V → V) (r : V → β) :
    (arrows p r).IsAcyclic := by
  classical
  intro a w hw
  obtain ⟨x, hx, hm⟩ := w.support.toFinset.exists_max_image r
    ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hs := List.mem_toFinset.mp hx
  let t := w.rotate x hs
  have ht : t.IsCycle := hw.rotate hs
  have unique : ∀ y ∈ t.support, (arrows p r).Adj x y → p x = y := by
    intro y hy he
    have hle := hm y (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x hs).mp hy))
    exact (he.resolve_right (fun h => hle.not_gt h.2)).1
  apply ht.snd_ne_penultimate
  exact (unique _ (t.getVert_mem_support _) (Walk.adj_snd ht.not_nil)).symm.trans
    (unique _ (t.getVert_mem_support _) (Walk.adj_penultimate ht.not_nil).symm)

private def Close (A : WForest V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ w : A.graph.Walk a b, (w.edges.map A.w).sum ≤ r

private theorem through_root (A : WForest V) {a b c : V} {r : ℝ≥0∞}
    (ha : Close A a c r) (hb : Close A b c r) : A.dist a b ≤ r + r := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine iInf_le_of_le (p.append q.reverse) ?_
  simpa using add_le_add hp hq

private theorem first_edge [Fintype V] (G : WGraph V) {U : Set V} {x z : V}
    (hne : x ≠ z) (hfin : G.distIn U x z ≠ ∞) :
    ∃ y ∈ U, G.graph.Adj x y ∧
      ENNReal.ofReal (G.w s(x, y)) + G.distIn U y z ≤ G.distIn U x z := by
  obtain ⟨p, hp, hw⟩ := route_min G le_rfl hfin
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x y z he p =>
    have hmem : ∀ a ∈ p.support, a ∈ U := fun a ha => hp a (by simp [ha])
    refine ⟨y, hmem y p.start_mem_support, he, ?_⟩
    have hle : G.distIn U y z ≤ G.walkWeight p := iInf_le_of_le p (iInf_le _ hmem)
    exact (add_le_add le_rfl hle).trans (by simpa [WGraph.walkWeight] using hw)

private theorem spanning_bound (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

variable [Fintype V] [DecidableEq V]

private theorem strong_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hrad : ∀ B ∈ P.parts, RadiusLE G true B R) :
    ∃ A : WForest V, A.IsSpanning G ∧
      ∀ x y, P.part x = P.part y → A.dist x y ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ c ∈ B.val, ∀ x ∈ B.val,
      G.distIn B.val c x ≤ ENNReal.ofReal R := fun B => hrad B.val B.property
  choose center _ hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  let d := fun x : V => G.distIn (P.part x) x (c x)
  have hd : ∀ x, d x ≤ ENNReal.ofReal R := by
    intro x
    have h := hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _))
    exact route_le G (route_rev G (route_min G h ENNReal.ofReal_ne_top))
  have hfin : ∀ x, d x ≠ ∞ := fun x => (hd x).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hparent : ∀ x, ∃ y, (x = c x ∧ y = x) ∨
      (G.graph.Adj x y ∧ c x = c y ∧ d y < d x ∧ ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x) := by
    intro x
    by_cases hx : x = c x
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    obtain ⟨y, hy, he, hw⟩ := first_edge G hx (hfin x)
    have hy' := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hy
    have hc := heq y x hy'
    have hw' : ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x := by
      simpa only [d, hy', hc] using hw
    have hp := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr he))
    exact ⟨y, Or.inr ⟨he, hc.symm,
      (ENNReal.lt_add_right (hfin y) hp.ne').trans_le (by rw [add_comm]; exact hw'), hw'⟩⟩
  choose p hp using hparent
  have hgraph : arrows p d ≤ G.graph := by
    have hdir : ∀ x, d (p x) < d x → G.graph.Adj x (p x) := by
      intro x hx
      rcases hp x with ⟨_, h⟩ | h
      · rw [h] at hx
        exact (lt_irrefl _ hx).elim
      exact h.1
    intro x y he
    rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hdir _ he
    · exact (hdir _ he).symm
  let A : WForest V := ⟨arrows p d, arrows_acyclic p d, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (edgeSet_mono hgraph he))⟩
  have reach : ∀ x, Close A x (c x) (d x) := by
    by_contra! hn
    let bad := Finset.univ.filter fun x => ¬ Close A x (c x) (d x)
    have hb : bad.Nonempty := by
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := bad.exists_min_image d hb
    apply (Finset.mem_filter.mp hx).2
    rcases hp x with ⟨he, _⟩ | ⟨_, hc, hlt, hw⟩
    · rw [← he]
      exact ⟨Walk.nil, by simp⟩
    have hr : Close A (p x) (c (p x)) (d (p x)) := by
      by_contra h
      exact hlt.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨w, hcost⟩ := hr
    rw [hc]
    have he : A.graph.Adj x (p x) := Or.inl ⟨rfl, hlt⟩
    refine ⟨.cons he w, ?_⟩
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl hcost).trans hw
  refine ⟨A, ⟨hgraph, fun _ _ => rfl⟩, ?_⟩
  intro x y h
  have hy := reach y
  rw [← heq x y h] at hy
  obtain ⟨p, hp⟩ := reach x
  obtain ⟨q, hq⟩ := hy
  exact through_root A ⟨p, hp.trans (hd x)⟩ ⟨q, hq.trans (hd y)⟩

private theorem weak_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hr : 0 < R) (hrad : ∀ B ∈ P.parts, RadiusLE G false B R) :
    ∃ F : Fin 2 → WForest V, (∀ i u v, G.dist u v ≤ (F i).dist u v) ∧
      ∀ u, ∃ i, ∀ v, P.part u = P.part v →
        (F i).dist u v ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ z : V, ∀ x ∈ B.val, G.dist z x ≤ ENNReal.ofReal R :=
    fun B => hrad B.val B.property
  choose center hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  have hroute : ∀ x, Route G Set.univ (c x) x (ENNReal.ofReal R) := by
    intro x
    exact route_ball G
      (hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _)))
      ENNReal.ofReal_ne_top
  let idx : V → ℤ := fun x => ((Fintype.equivFin (Finset V) (P.part x)).val : ℤ)
  have idx_eq : ∀ x y, idx x = idx y → c x = c y := by
    intro x y h
    exact heq _ _ ((Fintype.equivFin (Finset V)).injective (Fin.ext (Int.ofNat_inj.mp h)))
  let rank : Fin 2 → V → ℤ := fun i x =>
    2 * (if i = 0 then idx x else -idx x) + (if x = c x then 0 else 1)
  let F : Fin 2 → WForest V := fun i => ⟨arrows c (rank i), arrows_acyclic c (rank i),
    fun _ => ENNReal.ofReal R, fun _ _ => ENNReal.ofReal_pos.mpr hr⟩
  refine ⟨F, ?_, ?_⟩
  · intro i u v
    refine le_iInf fun w => ?_
    have path : Route G Set.univ u v (w.edges.map (F i).w).sum := by
      induction w with
      | nil => exact ⟨.nil, by simp, by simp [WGraph.walkWeight]⟩
      | @cons x y z he p ih =>
        have edge : Route G Set.univ x y (ENNReal.ofReal R) := by
          rcases he with ⟨hc, _⟩ | ⟨hc, _⟩
          · rw [← hc]
            exact route_rev G (hroute x)
          · rw [← hc]
            exact hroute y
        rw [Walk.edges_cons, List.map_cons, List.sum_cons]
        exact route_add G edge ih
    obtain ⟨p, _, hp⟩ := path
    exact iInf_le_of_le p hp
  · intro u
    have horder : ∃ i : Fin 2, ∀ x, P.part u = P.part x → x ≠ c x → rank i (c x) < rank i x := by
      have helper : ∀ x, P.part u = P.part x → idx u = idx x ∧ idx (c u) = idx (c x) := by
        intro x he
        exact ⟨by simp only [idx, he], by rw [heq u x he]⟩
      by_cases h : idx (c u) ≤ idx u
      · refine ⟨0, ?_⟩
        intro x he hn
        obtain ⟨h₁, h₂⟩ := helper x he
        have he' : idx (c x) = idx x → c x = c (c x) := fun h => (idx_eq _ _ h).symm
        simp only [rank, if_true, if_neg hn]
        split
        · omega
        next hc =>
          have hne := mt he' hc
          omega
      · refine ⟨1, ?_⟩
        intro x he hn
        obtain ⟨h₁, h₂⟩ := helper x he
        simp only [rank, one_ne_zero, if_false, if_neg hn]
        split <;> omega
    obtain ⟨i, hi⟩ := horder
    have hpath : ∀ x, P.part u = P.part x → Close (F i) x (c u) (ENNReal.ofReal R) := by
      intro x he
      rw [heq u x he]
      by_cases hx : x = c x
      · rw [← hx]
        exact ⟨.nil, by simp⟩
      have ha : (F i).graph.Adj x (c x) := Or.inl ⟨rfl, hi x he hx⟩
      exact ⟨.cons ha .nil, by simp [F]⟩
    exact ⟨i, fun v hv => through_root (F i) (hpath u rfl) (hpath v hv)⟩

private theorem single_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V))
    (strong : Bool) (R : ℝ) (hr : 0 < R) (hrad : ∀ B ∈ P.parts, RadiusLE G strong B R) :
    ∃ F : Fin (if strong = true then 1 else 2) → WForest V,
      (∀ i u v, G.dist u v ≤ (F i).dist u v) ∧
      (strong = true → ∀ i, (F i).IsSpanning G) ∧
      ∀ u, ∃ i, ∀ v, P.part u = P.part v →
        (F i).dist u v ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  cases strong with
  | false =>
    obtain ⟨F, hf, hd⟩ := weak_layer G P R hr hrad
    exact ⟨F, hf, by simp, hd⟩
  | true =>
    obtain ⟨A, hs, hd⟩ := strong_layer G P R hrad
    exact ⟨fun _ => A, fun _ => spanning_bound G A hs, fun _ _ => hs, fun x => ⟨0, hd x⟩⟩

end Forests

private noncomputable def clusterHST {V : Type} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (t : ℝ≥0∞) : HST V where
  leaves := Set.univ
  ρ x y := if x = y then 0 else if P.part x = P.part y then t else ∞
  self := by simp
  symm := by intro x y; simp only [eq_comm (a := y) (b := x), eq_comm (a := P.part y) (b := P.part x)]
  ultra := by
    intro x _ y _ z _
    split_ifs <;> first | exact le_top | exact bot_le | exact le_max_left _ _ | exact le_max_right _ _ | grind
  off := by simp

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (strong nbhd : Bool)
    (Δ α : ℝ) (s : ℕ) (Pi : Fin s → Finpartition (Finset.univ : Finset V))
    (hΔ : 0 < Δ) (hα : 0 < α) (hC : IsPairwiseCover G strong Δ α Pi)
    (hN : nbhd = true → IsNeighborhoodCover G strong Δ α Pi) :
    (∃ m ≤ (if strong = true then s else 2 * s), ∃ F : Fin m → WForest V,
        IsForestCover G F ∧ ForestScaleLE G F Δ (2 * α) ∧
        (strong = true → ∀ i, (F i).IsSpanning G) ∧
        (nbhd = true → ForestRamseyScale G F Δ (2 * α))) ∧
    (∃ m ≤ s, ∃ H : Fin m → HST V,
        IsHSTCover G H ∧ HSTScaleLE G H Δ (2 * α) ∧
        (nbhd = true → HSTRamseyScale G H Δ (2 * α))) := by
  classical
  let d := if strong = true then 1 else 2
  let t := ENNReal.ofReal (2 * α * Δ)
  have ht : ENNReal.ofReal (α * Δ) + ENNReal.ofReal (α * Δ) = t := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold t
    congr 1
    ring
  choose F hdom hspan hdiam using fun i => single_layer G (Pi i) strong (α * Δ)
    (by positivity) (hC.1 i)
  have pair : ∀ u v, G.dist u v ≤ ENNReal.ofReal Δ → ∃ i, (Pi i).part u = (Pi i).part v := by
    intro u v h
    obtain ⟨i, C, hC, hu, hv⟩ := hC.2 u v h
    exact ⟨i, ((Pi i).part_eq_of_mem hC hu).trans ((Pi i).part_eq_of_mem hC hv).symm⟩
  have ball : nbhd = true → ∀ u, ∃ i, ∀ v, G.dist u v ≤ ENNReal.ofReal Δ →
      (Pi i).part u = (Pi i).part v := by
    intro h u
    obtain ⟨i, C, hC, hall⟩ := (hN h).2 u
    exact ⟨i, fun v hv => ((Pi i).part_eq_of_mem hC (hall u (by simp [graph_self]))).trans
      ((Pi i).part_eq_of_mem hC (hall v hv)).symm⟩
  constructor
  · let e : (Fin d × Fin s) ≃ Fin (d * s) := Fintype.equivFinOfCardEq (by simp)
    let A := fun j => F (e.symm j).2 (e.symm j).1
    refine ⟨d * s, by cases strong <;> simp [d], A,
      fun _ => hdom _ _, ?_, fun h _ => hspan _ h _, ?_⟩
    · intro u v h
      obtain ⟨i, he⟩ := pair u v h
      obtain ⟨j, hj⟩ := hdiam i u
      exact ⟨e (j,i), by simpa [A, ht, t] using (hj v he).trans_eq ht⟩
    · intro h u
      obtain ⟨i, hi⟩ := ball h u
      obtain ⟨j, hj⟩ := hdiam i u
      exact ⟨e (j,i), fun v hv => by simpa [A, t] using (hj v (hi v hv)).trans_eq ht⟩
  · let H := fun i => clusterHST (Pi i) t
    have hclose : ∀ i u v, (Pi i).part u = (Pi i).part v → (H i).ρ u v ≤ t := by
      intro i u v h
      simp [H, clusterHST, h]
      split <;> simp
    refine ⟨s, le_rfl, H, ?_, ?_, ?_⟩
    · intro i u v
      simp only [H, clusterHST]
      split
      next he => simp [he, graph_self]
      split
      next he =>
        obtain ⟨j, hj⟩ := hdiam i u
        exact (hdom i j u v).trans ((hj v he).trans_eq ht)
      exact le_top
    · intro u v h
      obtain ⟨i, hi⟩ := pair u v h
      exact ⟨i, hclose _ _ _ hi⟩
    · intro h u
      obtain ⟨i, hi⟩ := ball h u
      exact ⟨i, fun v hv => hclose _ _ _ (hi v hv)⟩
