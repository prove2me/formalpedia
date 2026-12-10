-- Prove2me | solution 2 for TenChallenges.challenge_04
-- status  : ACCEPTED   (disprove)
-- author  : @Max Petersen
-- created : 2026-12-09T23:09:20.800676+00:00
-- url     : https://prove2.me/submissions/dd160468-defb-493b-add8-1c5ead21de4d

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Definitions.hex_e1.hex_14.Def_TenChallenges_Challenge_04
import Theorems.hex_0c.hex_e7.Thm_OAI_SidorenkoCounterexample_main
open SimpleGraph
open Classical
namespace SolBridge
open OAI.SidorenkoCounterexample
/-- Vertex of face `j` in slot `k` (row of the faces table). -/
def faceVertex : Fin 22 → Fin 3 → Fin 13 := ![![0, 1, 3], ![0, 1, 9], ![0, 2, 3], ![0, 2, 9], ![1, 3, 10], ![1, 7, 10], ![1, 7, 12], ![1, 9, 12], ![2, 3, 4], ![2, 4, 9], ![3, 4, 11], ![3, 10, 11], ![4, 8, 9], ![4, 8, 11], ![5, 6, 7], ![5, 6, 11], ![5, 7, 10], ![5, 10, 11], ![6, 7, 12], ![6, 8, 11], ![6, 8, 12], ![8, 9, 12]]
theorem faceVertex_correct : ∀ j, faces j = {faceVertex j 0, faceVertex j 1, faceVertex j 2} := by decide
theorem faceVertex_injective : ∀ j, Function.Injective (faceVertex j) := by decide
theorem faceVertex_mem (j : Fin 22) (k : Fin 3) : faceVertex j k ∈ faces j := by
  rw [faceVertex_correct]; fin_cases k <;> simp
theorem faceVertex_surj (j : Fin 22) (i : Fin 13) (hi : i ∈ faces j) : ∃ k, faceVertex j k = i := by
  rw [faceVertex_correct] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
abbrev ActCorner := Fin 22 × Fin 3
def cornerEdge (k : ActCorner) : Sym2 PatternVertex := s(Sum.inl (faceVertex k.1 k.2), Sum.inr k.1)
theorem cornerEdge_injective : Function.Injective cornerEdge := by
  rintro ⟨j, r⟩ ⟨j', r'⟩ h
  simp only [cornerEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, or_false] at h
  obtain ⟨h, hj⟩ := h
  subst j'
  exact congrArg (Prod.mk j) (faceVertex_injective j h)
lemma platHom_eq_oai {A B : Type*} [Fintype A] [Fintype B] (F : SimpleGraph A) (G : SimpleGraph B) :
    _root_.homDensity F G = OAI.SidorenkoCounterexample.homDensity F G := by
  unfold _root_.homDensity OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.homCount
  simp only [Nat.card_eq_fintype_card]
noncomputable def homK2EquivDart {W : Type*} (G : SimpleGraph W) :
    {f : Fin 2 → W // ∀ u v, (completeGraph (Fin 2)).Adj u v → G.Adj (f u) (f v)} ≃ G.Dart where
  toFun f := ⟨(f.1 0, f.1 1), f.2 0 1 (by simp [completeGraph])⟩
  invFun d := ⟨fun i => if i = 0 then d.1.1 else d.1.2, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [completeGraph, d.2, d.2.symm]⟩
  left_inv f := by apply Subtype.ext; funext i; fin_cases i <;> simp
  right_inv d := by obtain ⟨⟨x, y⟩, hxy⟩ := d; simp only [SimpleGraph.Dart.mk.injEq, Prod.mk.injEq]; exact ⟨rfl, rfl⟩
lemma K2_eq_edgeDensity {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    _root_.homDensity (completeGraph (Fin 2)) G = OAI.SidorenkoCounterexample.edgeDensity G := by
  have hnum : OAI.SidorenkoCounterexample.homCount (completeGraph (Fin 2)) G = 2 * Nat.card G.edgeSet := by
    unfold OAI.SidorenkoCounterexample.homCount
    rw [Nat.card_congr (homK2EquivDart G), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      G.dart_card_eq_sum_degrees, G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
  rw [platHom_eq_oai]
  unfold OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.edgeDensity
  rw [hnum]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; push_cast; ring
lemma H_bipartite : ∃ X Y : Set PatternVertex, H.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact Sum.inr_ne_inl hj
  · intro v w hadj
    cases v with
    | inl i =>
      cases w with
      | inl j => exfalso; simp only [H, incidence] at hadj
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr j =>
      cases w with
      | inl i => exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
      | inr j' => exfalso; simp only [H, incidence] at hadj
  · ext x; cases x <;> simp
lemma corner_mem (k : ActCorner) : cornerEdge k ∈ H.edgeSet := by
  simp only [cornerEdge, SimpleGraph.mem_edgeSet]
  show H.Adj _ _
  simp only [H, incidence]
  exact faceVertex_mem k.1 k.2
lemma H_card_edges : Nat.card H.edgeSet = 66 := by
  have hinj : Function.Injective (fun k : ActCorner => (⟨cornerEdge k, corner_mem k⟩ : H.edgeSet)) := by
    intro k₁ k₂ hk; exact cornerEdge_injective (congrArg Subtype.val hk)
  have hsurj : Function.Surjective (fun k : ActCorner => (⟨cornerEdge k, corner_mem k⟩ : H.edgeSet)) := by
    intro e
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep e.1
    have hadj : H.Adj a b := by
      have hmem : e.1 ∈ H.edgeSet := e.2
      rw [← hab] at hmem; rwa [SimpleGraph.mem_edgeSet] at hmem
    cases a with
    | inl i =>
      cases b with
      | inl j => exfalso; simp only [H, incidence] at hadj
      | inr j =>
        obtain ⟨k', hk'⟩ := faceVertex_surj j i hadj
        refine ⟨(j, k'), ?_⟩
        apply Subtype.ext; show cornerEdge (j, k') = e.1
        simp only [cornerEdge]; rw [← hab, hk']
    | inr j =>
      cases b with
      | inl i =>
        obtain ⟨k', hk'⟩ := faceVertex_surj j i hadj
        refine ⟨(j, k'), ?_⟩
        apply Subtype.ext; show cornerEdge (j, k') = e.1
        simp only [cornerEdge]; rw [← hab, hk', Sym2.eq_swap]
      | inr j' => exfalso; simp only [H, incidence] at hadj
  have h := Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
  rw [← h, Nat.card_eq_fintype_card]; decide
lemma platSidorenko_iff {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    SidorenkoFor H G ↔ OAI.SidorenkoCounterexample.homDensity H G ≥
      (OAI.SidorenkoCounterexample.edgeDensity G) ^ 66 := by
  unfold SidorenkoFor; rw [platHom_eq_oai, K2_eq_edgeDensity, H_card_edges]
end SolBridge
theorem solution :
    ¬ (∀ {W V : Type} [Fintype W] [Fintype V] [Nonempty V]
      (H : SimpleGraph W) (G : SimpleGraph V),
      (∃ X Y : Set W, H.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ) →
      SidorenkoFor H G) := by
  intro hall
  obtain ⟨n, hn, G, _hGedge, hlt⟩ := OAI.SidorenkoCounterexample.main
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsid := hall OAI.SidorenkoCounterexample.H G SolBridge.H_bipartite
  rw [SolBridge.platSidorenko_iff] at hsid
  exact not_lt_of_ge hsid hlt
