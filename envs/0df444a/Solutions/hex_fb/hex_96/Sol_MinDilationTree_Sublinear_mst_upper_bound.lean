-- Prove2me | solution 1 for MinDilationTree.Sublinear.mst_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:06:41.698165+00:00
-- url     : https://prove2.me/submissions/54684d10-c97c-4dd0-8138-d326d8ea5b9c

import Mathlib
import Definitions.hex_58.hex_36.Def_MinDilationTree_Sublinear_GeometricGraph

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.Trans

open CombOpt.SpanningTree DoublingMST

/-- simple walk → multigraph walk -/
theorem toMulti {n : ℕ} (H : SimpleGraph (Fin n)) : ∀ {u v : Fin n} (w : H.Walk u v),
    ∃ q : (completeGraph n).Walk u v, q.edges = w.edges ∧ q.support = w.support := by
  intro u v w
  induction w with
  | nil => exact ⟨Graph.Walk.nil _, rfl, rfl⟩
  | @cons a b c h w ih =>
    obtain ⟨q, hq1, hq2⟩ := ih
    refine ⟨Graph.Walk.cons s(a, b) (by rfl) q, ?_, ?_⟩
    · simp [Graph.Walk.edges, hq1]
    · simp [Graph.Walk.support, hq2]

theorem ofMulti {n : ℕ} (H : SimpleGraph (Fin n)) : ∀ {u v : Fin n} (q : (completeGraph n).Walk u v),
    (∀ e ∈ q.edges, e ∈ H.edgeSet) →
    ∃ w : H.Walk u v, w.edges = q.edges ∧ w.support = q.support := by
  intro u v q
  induction q with
  | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons a b c e h q ih =>
    intro hq
    have he : e ∈ H.edgeSet := hq e (by simp [Graph.Walk.edges])
    have h' : e = s(a, b) := by simpa [completeGraph] using h
    subst h'
    obtain ⟨w, hw1, hw2⟩ := ih (fun x hx => hq x (by simp [Graph.Walk.edges, hx]))
    have hadj : H.Adj a b := he
    refine ⟨SimpleGraph.Walk.cons hadj w, ?_, ?_⟩
    · simp [Graph.Walk.edges, hw1]
    · simp [Graph.Walk.support, hw2]

theorem dropLast_nodup_iff {α : Type*} (v : α) (t : List α) (hlast : t.getLast? = some v) :
    (v :: t).dropLast.Nodup ↔ t.Nodup := by
  rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
  · simp at hlast
  · simp at hlast
    subst hlast
    have : (b :: (t' ++ [b])).dropLast = b :: t' := by
      rw [← List.cons_append, List.dropLast_concat]
    simp only [List.concat_eq_append]
    rw [this, List.nodup_cons, List.nodup_append]
    simp
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> first | exact h1 | exact h2 | (intro a ha hab; subst hab; exact h1 ha) | (intro hb; exact h2 _ hb rfl)


theorem support_bridge {n : ℕ} (H : SimpleGraph (Fin n)) {v : Fin n} (c : H.Walk v v) :
    c.support.dropLast.Nodup ↔ c.support.tail.Nodup := by
  have h1 : c.support = v :: c.support.tail := (SimpleGraph.Walk.cons_tail_support c).symm
  by_cases hn : c.support.tail = []
  · rw [h1, hn]; simp
  have h2 : c.support.tail.getLast? = some v := by
    have hl : c.support.length ≠ 1 := by
      intro h; apply hn; rw [List.length_eq_one_iff] at h; obtain ⟨x, hx⟩ := h; rw [hx]; rfl
    rw [List.getLast?_tail, if_neg hl]
    rw [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil c)]
    simp
  conv_lhs => rw [h1]
  exact dropLast_nodup_iff v _ h2

theorem spanning_iff {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin n)) [Fintype H.edgeSet] :
    (completeGraph n).IsSpanningTree H.edgeFinset ↔ H.IsTree := by
  constructor
  · rintro ⟨hc, hf⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hconn : H.Connected := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨p, hp⟩ := hc u v
      have : ∀ {a b : Fin n} (q : (completeGraph n).Walk a b),
          (∀ e ∈ q.edges, e ∈ H.edgeFinset) → H.Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons x y z e h q ih =>
          intro hq
          have he : e ∈ H.edgeFinset := hq e (by simp [Graph.Walk.edges])
          have h' : e = s(x, y) := by simpa [completeGraph] using h
          subst h'
          have : H.Adj x y := by simpa using he
          exact this.reachable.trans (ih fun a ha => hq a (by simp [Graph.Walk.edges, ha]))
      exact this p hp
    refine ⟨hconn, ?_⟩
    intro v c hc'
    apply hf
    obtain ⟨q, hq1, hq2⟩ := toMulti H c
    refine ⟨v, q, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hq1]; exact hc'.edges_nodup
    · rw [hq2]
      exact (support_bridge H c).2 hc'.support_nodup
    · rw [hq1]; have := hc'.three_le_length; simp [SimpleGraph.Walk.length_edges]; omega
    · intro e he; rw [hq1] at he; simpa using c.edges_subset_edgeSet he
  · intro hT
    have hconn := hT.connected
    constructor
    · intro u v
      obtain ⟨w⟩ := hconn.preconnected u v
      obtain ⟨q, hq1, hq2⟩ := toMulti H w
      refine ⟨q, fun e he => ?_⟩
      rw [hq1] at he; simpa using w.edges_subset_edgeSet he
    · rintro ⟨v, q, ⟨h1, h2, h3⟩, hq⟩
      obtain ⟨w, hw1, hw2⟩ := ofMulti H q (fun e he => by simpa using hq e he)
      refine hT.isAcyclic w ?_
      rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      refine ⟨by rw [hw1]; exact h1, ?_, ?_⟩
      · rintro rfl
        have := congrArg List.length hw1
        simp at this
        omega
      · rw [← support_bridge, hw2]; exact h2

end MinDilationTree.Sublinear.Dev.Trans
end

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear.Dev.Exch

open CombOpt.SpanningTree DoublingMST MinDilationTree.Sublinear

theorem split_walk {V : Type*} {G : SimpleGraph V} : ∀ {x y : V} (w : G.Walk x y) (e : Sym2 V),
    e ∈ w.edges → ∃ (a b : V) (h : G.Adj a b) (w1 : G.Walk x a) (w2 : G.Walk b y),
      s(a, b) = e ∧ w = w1.append (SimpleGraph.Walk.cons h w2) := by
  intro x y w e
  induction w with
  | nil => simp
  | @cons u v z h w ih =>
    intro he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨u, v, h, SimpleGraph.Walk.nil, w, rfl, rfl⟩
    · obtain ⟨a, b, h', w1, w2, h1, h2⟩ := ih he
      exact ⟨a, b, h', SimpleGraph.Walk.cons h w1, w2, h1, by simp [h2]⟩

theorem exchange_graph {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (i j : Fin n)
    (hij : i ≠ j) (hna : ¬ T.Adj i j) (P : T.Walk i j) (hP : P.IsPath) (e : Sym2 (Fin n))
    (he : e ∈ P.edges) :
    (SimpleGraph.fromEdgeSet (insert s(i, j) (T.edgeSet \ {e}))).IsTree ∧
    (SimpleGraph.fromEdgeSet (insert s(i, j) (T.edgeSet \ {e}))).edgeSet =
      insert s(i, j) (T.edgeSet \ {e}) := by
  classical
  set Hs : Set (Sym2 (Fin n)) := insert s(i, j) (T.edgeSet \ {e}) with hHs
  set H := SimpleGraph.fromEdgeSet Hs with hH
  have hnd : ∀ x ∈ Hs, ¬ x.IsDiag := by
    intro x hx
    rcases hx with rfl | ⟨hx, _⟩
    · simpa using hij
    · exact T.not_isDiag_of_mem_edgeSet hx
  have hes : H.edgeSet = Hs := by
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    ext x; simp only [Set.mem_diff, Sym2.mem_diagSet]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, hnd x h⟩
  refine ⟨?_, hes⟩
  have heT : e ∈ T.edgeSet := P.edges_subset_edgeSet he
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · -- connectivity
    obtain ⟨a, b, hab, w1, w2, hE, hsplit⟩ := split_walk P e he
    have hnd2 := hP.isTrail.edges_nodup
    rw [hsplit, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons] at hnd2
    rw [List.nodup_append, List.nodup_cons] at hnd2
    obtain ⟨hn1, ⟨hn2, _⟩, hdisj⟩ := hnd2
    have e1 : e ∉ w1.edges := fun h => hdisj e h e (by simp [hE]) rfl
    have e2 : e ∉ w2.edges := by rw [← hE] at *; exact hn2
    have hw1 : ∀ x ∈ w1.edges, x ∈ H.edgeSet := by
      intro x hx
      rw [hes]; right
      exact ⟨w1.edges_subset_edgeSet hx, fun h => e1 (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact hx)⟩
    have hw2 : ∀ x ∈ w2.edges, x ∈ H.edgeSet := by
      intro x hx
      rw [hes]; right
      exact ⟨w2.edges_subset_edgeSet hx, fun h => e2 (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact hx)⟩
    have r1 : H.Reachable i a := ⟨w1.transfer H hw1⟩
    have r2 : H.Reachable b j := ⟨w2.transfer H hw2⟩
    have hadjij : H.Adj i j := by
      show s(i, j) ∈ H.edgeSet
      rw [hes]; exact Or.inl rfl
    have rab : H.Reachable a b := r1.symm.trans (hadjij.reachable.trans r2.symm)
    have key : ∀ u v, T.Adj u v → H.Reachable u v := by
      intro u v huv
      by_cases hs : s(u, v) = e
      · rw [← hE] at hs
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact rab
        · subst h1; subst h2; exact rab.symm
      · have : H.Adj u v := by
          show s(u, v) ∈ H.edgeSet
          rw [hes]; right; exact ⟨huv, hs⟩
        exact this.reachable
    have hreach : ∀ u v, T.Reachable u v → H.Reachable u v := by
      rintro u v ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact (key _ _ h).trans ih
    haveI : Nonempty (Fin n) := hT.connected.nonempty
    exact ⟨fun u v => hreach u v (hT.connected.preconnected u v)⟩
  · -- cardinality
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
    rw [hes, Nat.card_coe_set_eq] 
    rw [Nat.card_coe_set_eq] at h1
    rw [Set.ncard_insert_of_notMem, Set.ncard_diff_singleton_of_mem heT]
    · have : 0 < T.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨e, heT⟩
      omega
    · intro hm; exact hna hm.1

end MinDilationTree.Sublinear.Dev.Exch
end

section
set_option autoImplicit false
open scoped ENNReal

namespace MinDilationTree.Sublinear.Dev.Mst

open CombOpt.SpanningTree DoublingMST MinDilationTree.Sublinear

theorem edgeCost_norm {n : ℕ} (p : Fin n → Plane) (a b : Fin n) :
    edgeCost (fun i j => ‖p i - p j‖) s(a, b) = ‖p a - p b‖ := by
  simp [edgeCost, norm_sub_rev (p b) (p a)]

theorem edge_le {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Plane) (T : SimpleGraph (Fin n))
    (hT : IsEuclideanMST p T) (i j : Fin n) (hij : i ≠ j) (hna : ¬ T.Adj i j)
    (P : T.Walk i j) (hP : P.IsPath) (e : Sym2 (Fin n)) (he : e ∈ P.edges) :
    edgeCost (fun i j => ‖p i - p j‖) e ≤ ‖p i - p j‖ := by
  classical
  have hS : graphEdges T = T.edgeFinset := by
    unfold graphEdges; ext x; simp
  obtain ⟨hspan, -, hmin⟩ := hT
  rw [hS] at hspan hmin
  have hTt : T.IsTree := (Trans.spanning_iff hn T).1 hspan
  obtain ⟨hHt, hHe⟩ := Exch.exchange_graph T hTt i j hij hna P hP e he
  set H := SimpleGraph.fromEdgeSet (insert s(i, j) (T.edgeSet \ {e})) with hH
  have hspan' := (Trans.spanning_iff hn H).2 hHt
  have hle := hmin _ hspan' (Finset.subset_univ _)
  have heS : e ∈ T.edgeFinset := by simpa using P.edges_subset_edgeSet he
  have hHf : @SimpleGraph.edgeFinset _ H _ = insert s(i, j) (T.edgeFinset.erase e) := by
    ext x
    simp only [SimpleGraph.mem_edgeFinset, hHe, Finset.mem_insert, Finset.mem_erase,
      Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    simp
    tauto
  have hnot : s(i, j) ∉ T.edgeFinset.erase e := by
    intro h; apply hna; simpa using (Finset.mem_erase.1 h).2
  unfold treeWeight at hle
  rw [hHf, Finset.sum_insert hnot, ← Finset.add_sum_erase _ _ heS] at hle
  rw [edgeCost_norm] at hle
  have := Finset.add_sum_erase T.edgeFinset (edgeCost fun i j => ‖p i - p j‖) heS
  linarith


theorem walkLength_le {n : ℕ} (p : Fin n → Plane) (G : SimpleGraph (Fin n)) (D : ℝ) :
    ∀ {u v : Fin n} (w : G.Walk u v), (∀ x y, s(x, y) ∈ w.edges → ‖p x - p y‖ ≤ D) →
      walkLength p G w ≤ (w.length : ℝ≥0∞) * ENNReal.ofReal D := by
  intro u v w
  induction w with
  | nil => intro _; simp [walkLength]
  | @cons a b c h w ih =>
    intro hw
    have h1 : ‖p a - p b‖ ≤ D := hw a b (by simp)
    have h2 := ih (fun x y hxy => hw x y (by simp [hxy]))
    simp only [walkLength, SimpleGraph.Walk.length_cons]
    calc ENNReal.ofReal ‖p a - p b‖ + walkLength p G w
        ≤ ENNReal.ofReal D + (w.length : ℝ≥0∞) * ENNReal.ofReal D :=
          add_le_add (ENNReal.ofReal_le_ofReal h1) h2
      _ = ((w.length + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D := by
          push_cast; ring

theorem mst_upper_bound' {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Plane)
    (hp : Function.Injective p) (T : SimpleGraph (Fin n)) (hT : IsEuclideanMST p T) :
    dilation p T ≤ ENNReal.ofReal ((n : ℝ) - 1) := by
  classical
  have hTt : T.IsTree := by
    have hS : graphEdges T = T.edgeFinset := by
      unfold graphEdges; ext x; simp
    have := hT.1
    rw [hS] at this
    exact (Trans.spanning_iff hn T).1 this
  unfold dilation
  refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
  have h2 : 2 ≤ n := by
    have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij; omega
  set D : ℝ := ‖p i - p j‖ with hD
  have hDpos : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hij))
  obtain ⟨P, hP, hPe⟩ : ∃ P : T.Walk i j, P.IsPath ∧
      ∀ x y, s(x, y) ∈ P.edges → ‖p x - p y‖ ≤ D := by
    by_cases hadj : T.Adj i j
    · refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [hadj.ne], ?_⟩
      intro x y hxy
      simp at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · exact (norm_sub_rev _ _).le
    · obtain ⟨w⟩ := hTt.connected.preconnected i j
      refine ⟨w.toPath.1, w.toPath.2, ?_⟩
      intro x y hxy
      have := edge_le hn p T hT i j hij hadj w.toPath.1 w.toPath.2 _ hxy
      rwa [edgeCost_norm] at this
  have hlen : P.length ≤ n - 1 := by
    have := hP.length_lt; simp at this; omega
  have hwl := walkLength_le p T D P hPe
  have hdist : graphDistance p T i j ≤ ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D :=
    (iInf_le _ P).trans (hwl.trans (by gcongr))
  unfold pairDilation
  have hne0 : ENNReal.ofReal ‖p i - p j‖ ≠ 0 := by
    rw [← hD]; simpa using hDpos
  calc graphDistance p T i j / ENNReal.ofReal ‖p i - p j‖
      ≤ (((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal D) / ENNReal.ofReal D := by
        rw [← hD]; exact ENNReal.div_le_div_right hdist _
    _ = ((n - 1 : ℕ) : ℝ≥0∞) := ENNReal.mul_div_cancel_right (by simpa using hDpos) ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((n : ℝ) - 1) := by
        rw [← ENNReal.ofReal_natCast]; congr 1; push_cast [Nat.cast_sub hn]; ring

end MinDilationTree.Sublinear.Dev.Mst
end

section
set_option autoImplicit false

namespace MinDilationTree.Sublinear

theorem chk_mst_upper_bound {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Plane)
    (hp : Function.Injective p) (T : SimpleGraph (Fin n)) (hT : IsEuclideanMST p T) :
    dilation p T ≤ ENNReal.ofReal ((n : ℝ) - 1) :=
  Dev.Mst.mst_upper_bound' hn p hp T hT

end MinDilationTree.Sublinear
end

theorem solution : type_of% @MinDilationTree.Sublinear.chk_mst_upper_bound := @MinDilationTree.Sublinear.chk_mst_upper_bound
