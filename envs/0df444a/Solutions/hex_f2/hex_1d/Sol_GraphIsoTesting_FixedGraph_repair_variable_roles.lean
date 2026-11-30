-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.repair_variable_roles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:57.103261+00:00
-- url     : https://prove2.me/submissions/ec11d431-bbaa-4be1-bc01-ee645df72a63

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget
import Theorems.hex_bb.hex_17.Thm_GraphIsoTesting_FixedGraph_gadget_vertex_degree
import Theorems.hex_41.hex_27.Thm_GraphIsoTesting_FixedGraph_exists_perm_respecting_classes
import Theorems.hex_ab.hex_5c.Thm_GraphIsoTesting_FixedGraph_edgeMismatch_le_of_eqOn
namespace GraphIsoTesting.FixedGraph
theorem REP_edgeMismatch_eq {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (π : Equiv.Perm V) :
    edgeMismatch G H π = (((G.edgeFinset.image (Sym2.map π)) \ H.edgeFinset) ∪
      (H.edgeFinset \ (G.edgeFinset.image (Sym2.map π)))).card := by
  unfold edgeMismatch
  convert rfl

theorem REP_card_bad_le {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (π : Equiv.Perm V) (S : Finset V)
    (hS : ∀ u ∈ S, G.degree u ≠ H.degree (π u)) : S.card ≤ 2 * edgeMismatch G H π := by
  rw [REP_edgeMismatch_eq]
  set T := G.edgeFinset.image (Sym2.map π) with hT
  set M := (T \ H.edgeFinset) ∪ (H.edgeFinset \ T) with hM
  have key : ∀ u ∈ S, ∃ e ∈ M, π u ∈ e := by
    intro u hu
    by_contra hno
    push Not at hno
    have hfil : T.filter (fun x => π u ∈ x) = H.edgeFinset.filter (fun x => π u ∈ x) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hux⟩
        refine ⟨?_, hux⟩
        by_contra hxH
        exact hno x (by rw [hM]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxH⟩)) hux
      · rintro ⟨hx, hux⟩
        refine ⟨?_, hux⟩
        by_contra hxT
        exact hno x (by rw [hM]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)) hux
    have himg : T.filter (fun x => π u ∈ x) = (G.edgeFinset.filter (fun x => u ∈ x)).image (Sym2.map π) := by
      ext x
      simp only [hT, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hux⟩
        refine ⟨e, ⟨he, ?_⟩, rfl⟩
        obtain ⟨a, ha, hau⟩ := Sym2.mem_map.mp hux
        rw [π.injective hau] at ha; exact ha
      · rintro ⟨e, ⟨he, hue⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u, hue, rfl⟩⟩
    have c1 : (T.filter (fun x => π u ∈ x)).card = G.degree u := by
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective π.injective),
        ← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    have c2 : (H.edgeFinset.filter (fun x => π u ∈ x)).card = H.degree (π u) := by
      rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hS u hu (by rw [← c1, ← c2, hfil])
  have hsub : S.image π ⊆ M.biUnion (fun e => Finset.univ.filter (fun w => w ∈ e)) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e, he, hue⟩ := key u hu
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩⟩
  have h2 : ∀ e : Sym2 V, (Finset.univ.filter (fun w => w ∈ e)).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      calc (Finset.univ.filter (fun w => w ∈ s(a, b))).card ≤ ({a, b} : Finset V).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Sym2.mem_iff] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hw.2
        _ ≤ 2 := Finset.card_le_two
  calc S.card = (S.image π).card := (Finset.card_image_of_injective _ π.injective).symm
    _ ≤ (M.biUnion (fun e => Finset.univ.filter (fun w => w ∈ e))).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ M, (Finset.univ.filter (fun w => w ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum (fun e _ => h2 e)
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
def REP_cls {m k : ℕ} : GadgetVertex m k → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

def REP_f : Fin 3 → ℕ := ![2, 13, 4]

theorem REP_f_inj : Function.Injective REP_f := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [REP_f]

theorem REP_vertexDegree_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : vertexDegree G v = G.degree v := by
  unfold vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert rfl

theorem REP_deg {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit)
    (v : GadgetVertex m k) : vertexDegree (gadgetGraph A h b) v = REP_f (REP_cls v) := by
  obtain ⟨h1, h2, h3, h4⟩ := gadget_vertex_degree A h b
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
  · exact h1 i
  · exact h2 i s
  · exact h3 j
  · exact h4 j a

theorem REP_degBound {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit) :
    DegreeBound (gadgetGraph A h b) 13 := by
  have hv : ∀ v, vertexDegree (gadgetGraph A h b) v ≤ 13 := by
    intro v; rw [REP_deg]; generalize REP_cls v = c; fin_cases c <;> simp [REP_f]
  unfold DegreeBound
  intro v
  have := hv v
  unfold vertexDegree at this
  convert this

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) (π : Equiv.Perm (GadgetVertex m k)) :
    ∃ μ : Equiv.Perm (GadgetVertex m k), RolePreserving μ ∧
      gadgetMismatch A h b μ ≤ (1 + 4 * 13) * gadgetMismatch A h b π := by
  classical
  obtain ⟨μ, hμc, hμπ⟩ := exists_perm_respecting_classes (REP_cls (m := m) (k := k)) REP_cls
    (fun _ => rfl) π
  set S := Finset.univ.filter (fun v => REP_cls (π v) ≠ REP_cls v) with hSdef
  have hS : ∀ v, v ∉ S → μ v = π v := by
    intro v hv
    apply hμπ
    by_contra hc
    exact hv (by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩)
  have hbad : ∀ u ∈ S, (gadgetGraph A h 0).degree u ≠ (gadgetGraph A h b).degree (π u) := by
    intro u hu
    rw [hSdef, Finset.mem_filter] at hu
    rw [← REP_vertexDegree_eq, ← REP_vertexDegree_eq, REP_deg, REP_deg]
    intro he
    exact hu.2 (REP_f_inj he).symm
  have hScard := REP_card_bad_le (gadgetGraph A h 0) (gadgetGraph A h b) π S hbad
  have hmod := edgeMismatch_le_of_eqOn (gadgetGraph A h 0) (gadgetGraph A h b) 13
    (REP_degBound A h 0) π μ S hS
  refine ⟨μ, ⟨fun v => ?_, fun v => ?_⟩, ?_⟩
  · have hc := hμc v
    constructor
    · rintro ⟨i, rfl⟩
      revert hc
      rcases μ (variableAnchor i) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
        simp [REP_cls, variableAnchor]
    · rintro ⟨i, hi⟩
      rw [hi] at hc
      revert hc
      rcases v with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;> simp [REP_cls, variableAnchor]
  · have hc := hμc v
    constructor
    · rintro ⟨i, s, rfl⟩
      revert hc
      rcases μ (valueVertex i s) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
        simp [REP_cls, valueVertex]
    · rintro ⟨i, s, hi⟩
      rw [hi] at hc
      revert hc
      rcases v with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;> simp [REP_cls, valueVertex]
  · unfold gadgetMismatch
    omega
