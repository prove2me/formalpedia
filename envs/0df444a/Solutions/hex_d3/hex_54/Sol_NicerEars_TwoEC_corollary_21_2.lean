-- Prove2me | solution 2 for NicerEars.TwoEC.corollary_21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:52:22.684699+00:00
-- url     : https://prove2.me/submissions/0aa30dd3-995c-41a0-ad45-f87cf9558ef8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_69.hex_de.Def_NicerEars_TwoEC_Earmuff
import Theorems.hex_db.hex_a5.Thm_NicerEars_TwoEC_theorem_20

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NicerEars.TwoEC

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every element of `Sym2 V` is of the form `s(a, b)`. -/
lemma sym2_rep (z : Sym2 V) : ∃ a b : V, z = s(a, b) := by
  induction z using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

lemma exists_edge_of_adj (G : Graph V E) (S : Finset E) {a b : V}
    (h : (G.spanGraph S).Adj a b) : ∃ e ∈ S, G.ends e = s(a, b) := by
  rw [Graph.spanGraph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨e, heS, hends⟩ := h.1
  exact ⟨e, Finset.mem_coe.mp heS, hends⟩

lemma adj_of_mem (G : Graph V E) (S : Finset E) {e : E} (he : e ∈ S) {a b : V}
    (hab : G.ends e = s(a, b)) : (G.spanGraph S).Adj a b := by
  have hne : a ≠ b := by
    intro h; subst h
    exact G.loopless e (by rw [hab]; simp)
  rw [Graph.spanGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨e, by simpa using he, hab⟩, hne⟩

lemma mem_cut_of (G : Graph V E) (W : Finset V) {e : E} {a b : V}
    (hab : G.ends e = s(a, b)) (ha : a ∈ W) (hb : b ∉ W) : e ∈ G.cut W := by
  simp only [Graph.cut, mem_filter, mem_univ, true_and]
  exact ⟨a, ha, b, hb, hab⟩

lemma cut_cases (G : Graph V E) (W : Finset V) {e : E} {a b : V}
    (hab : G.ends e = s(a, b)) (he : e ∈ G.cut W) :
    (a ∈ W ∧ b ∉ W) ∨ (b ∈ W ∧ a ∉ W) := by
  simp only [Graph.cut, mem_filter, mem_univ, true_and] at he
  obtain ⟨u, hu, v, hv, huv⟩ := he
  rw [hab] at huv
  rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact Or.inl ⟨hu, hv⟩
  · subst h1; subst h2; exact Or.inr ⟨hu, hv⟩

/-- Walking from inside `W` to outside `W` must use an edge of `S` crossing `W`. -/
lemma exists_cross_of_walk (G : Graph V E) (S : Finset E) (W : Finset V) :
    ∀ {u v : V}, (G.spanGraph S).Walk u v → u ∈ W → v ∉ W → ∃ e ∈ S, e ∈ G.cut W := by
  intro u v w
  induction w with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a b c hab p ih =>
      intro h1 h2
      by_cases hbW : b ∈ W
      · exact ih hbW h2
      · obtain ⟨e, heS, hends⟩ := exists_edge_of_adj G S hab
        exact ⟨e, heS, mem_cut_of G W hends h1 hbW⟩

lemma exists_not_mem_of_ne_univ {W : Finset V} (h : W ≠ univ) : ∃ v : V, v ∉ W := by
  by_contra hc
  exact h (eq_univ_of_forall fun v => not_not.1 fun hv => hc ⟨v, hv⟩)

/-- A connected spanning edge set crosses every nontrivial vertex set. -/
lemma exists_cross_of_connected (G : Graph V E) (S : Finset E)
    (hS : (G.spanGraph S).Connected) {W : Finset V} (hne : W.Nonempty) (hnu : W ≠ univ) :
    ∃ e ∈ S, e ∈ G.cut W := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hnu
  obtain ⟨w⟩ := hS.preconnected u v
  exact exists_cross_of_walk G S W w hu hv

/-- A 2-edge-connected spanning edge set meets every nontrivial cut at least twice:
one edge comes from connectivity, a second from connectivity after deleting the first. -/
lemma two_le_cut_filter (G : Graph V E) (F : Finset E) (hF : G.IsTwoECSpanning F)
    {W : Finset V} (hne : W.Nonempty) (hnu : W ≠ univ) :
    2 ≤ #((G.cut W).filter (fun e => e ∈ F)) := by
  obtain ⟨e₁, he₁F, he₁cut⟩ := exists_cross_of_connected G F hF.1 hne hnu
  obtain ⟨e₂, he₂F, he₂cut⟩ :=
    exists_cross_of_connected G (F.erase e₁) (hF.2 e₁ he₁F) hne hnu
  have hne12 : e₂ ≠ e₁ := Finset.ne_of_mem_erase he₂F
  have h2 : e₂ ∈ F := Finset.mem_of_mem_erase he₂F
  exact Finset.one_lt_card.2
    ⟨e₁, Finset.mem_filter.2 ⟨he₁cut, he₁F⟩, e₂, Finset.mem_filter.2 ⟨he₂cut, h2⟩,
      fun h => hne12 h.symm⟩

/-- The indicator vector of a 2-edge-connected spanning edge set is LP-feasible. -/
lemma lpFeasible_indicator (G : Graph V E) (F : Finset E) (hF : G.IsTwoECSpanning F) :
    G.LPFeasible (fun e => if e ∈ F then (1 : ℝ) else 0) := by
  refine ⟨fun e => by positivity, fun W hne hnu => ?_⟩
  rw [Finset.sum_boole]
  exact_mod_cast two_le_cut_filter G F hF hne hnu

lemma sum_indicator (F : Finset E) : ∑ e, (if e ∈ F then (1 : ℝ) else 0) = (#F : ℝ) := by
  rw [Finset.sum_boole]
  simp

lemma mem_crossing_iff (G : Graph V E) (P : Finpartition (univ : Finset V)) {e : E} {a b : V}
    (hab : G.ends e = s(a, b)) : e ∈ G.crossing P ↔ P.part a ≠ P.part b := by
  simp only [Graph.crossing, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, v, huv, hne⟩
    rw [hab] at huv
    rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact hne
    · subst h1; subst h2; exact fun hh => hne hh.symm
  · exact fun h => ⟨a, b, hab, h⟩

/-- An edge lies in the cut of exactly two parts when it crosses, and of none otherwise. -/
lemma card_parts_cut (G : Graph V E) (P : Finpartition (univ : Finset V)) (e : E) :
    #(P.parts.filter (fun W => e ∈ G.cut W)) = if e ∈ G.crossing P then 2 else 0 := by
  obtain ⟨a, b, hab⟩ := sym2_rep (G.ends e)
  have hmemA : P.part a ∈ P.parts := P.part_mem.2 (mem_univ a)
  have hmemB : P.part b ∈ P.parts := P.part_mem.2 (mem_univ b)
  have haA : a ∈ P.part a := P.mem_part (mem_univ a)
  have hbB : b ∈ P.part b := P.mem_part (mem_univ b)
  by_cases hdiff : P.part a = P.part b
  · rw [if_neg (by rw [mem_crossing_iff G P hab]; exact fun h => h hdiff)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro W hW hcut
    rcases cut_cases G W hab hcut with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hb (by rw [P.eq_of_mem_parts hW hmemA ha haA, hdiff]; exact hbB)
    · exact ha (by rw [P.eq_of_mem_parts hW hmemB hb hbB, ← hdiff]; exact haA)
  · rw [if_pos ((mem_crossing_iff G P hab).2 hdiff)]
    have hab' : G.ends e = s(b, a) := by rw [hab, Sym2.eq_swap]
    have hbnotA : b ∉ P.part a := fun h => hdiff (P.eq_of_mem_parts hmemA hmemB h hbB)
    have hanotB : a ∉ P.part b := fun h => hdiff (P.eq_of_mem_parts hmemA hmemB haA h)
    have hfil : P.parts.filter (fun W => e ∈ G.cut W) = {P.part a, P.part b} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hW, hcut⟩
        rcases cut_cases G W hab hcut with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact Or.inl (P.eq_of_mem_parts hW hmemA ha haA)
        · exact Or.inr (P.eq_of_mem_parts hW hmemB hb hbB)
      · rintro (rfl | rfl)
        · exact ⟨hmemA, mem_cut_of G _ hab haA hbnotA⟩
        · exact ⟨hmemB, mem_cut_of G _ hab' hbB hanotB⟩
    rw [hfil, Finset.card_insert_of_notMem (by simpa using hdiff), Finset.card_singleton]

/-- The double count: summing the cut constraints over the parts of a partition counts
every crossing edge exactly twice and every other edge not at all. -/
lemma sum_cut_parts (G : Graph V E) (x : E → ℝ) (P : Finpartition (univ : Finset V)) :
    ∑ W ∈ P.parts, ∑ e ∈ G.cut W, x e = 2 * ∑ e ∈ G.crossing P, x e := by
  calc ∑ W ∈ P.parts, ∑ e ∈ G.cut W, x e
      = ∑ W ∈ P.parts, ∑ e, (if e ∈ G.cut W then x e else 0) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ e, ∑ W ∈ P.parts, (if e ∈ G.cut W then x e else 0) := Finset.sum_comm
    _ = ∑ e, (#(P.parts.filter (fun W => e ∈ G.cut W)) : ℝ) * x e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ e, (if e ∈ G.crossing P then 2 * x e else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [card_parts_cut]
        split <;> simp
    _ = ∑ e ∈ G.crossing P, 2 * x e := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = 2 * ∑ e ∈ G.crossing P, x e := by rw [Finset.mul_sum]

/-- With at least two parts, no part is all of `V`. -/
lemma part_ne_univ (P : Finpartition (univ : Finset V)) (h : 1 < #P.parts)
    {W : Finset V} (hW : W ∈ P.parts) : W ≠ univ := by
  intro hWu
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 h
  obtain ⟨W', hW', hW'ne⟩ : ∃ W' ∈ P.parts, W' ≠ W := by
    by_cases hAW : A = W
    · exact ⟨B, hB, fun hh => hAB (hAW.trans hh.symm)⟩
    · exact ⟨A, hA, hAW⟩
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hW'
  exact hW'ne (P.eq_of_mem_parts hW' hW hv (by rw [hWu]; exact mem_univ v))

/-- The partition constraint of `LP(G, T)` follows from the cut constraints of `LP(G)`. -/
lemma crossing_ge (G : Graph V E) {x : E → ℝ} (hx : G.LPFeasible x)
    (P : Finpartition (univ : Finset V)) :
    (#P.parts : ℝ) - 1 ≤ ∑ e ∈ G.crossing P, x e := by
  have hnn : 0 ≤ ∑ e ∈ G.crossing P, x e := Finset.sum_nonneg fun e _ => hx.1 e
  rcases le_or_gt (#P.parts) 1 with h | h
  · have : (#P.parts : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have key : ∀ W ∈ P.parts, (2 : ℝ) ≤ ∑ e ∈ G.cut W, x e := fun W hW =>
      hx.2 W (P.nonempty_of_mem_parts hW) (part_ne_univ P h hW)
    have hsum : 2 * (#P.parts : ℝ) ≤ ∑ W ∈ P.parts, ∑ e ∈ G.cut W, x e := by
      calc 2 * (#P.parts : ℝ) = ∑ _W ∈ P.parts, (2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum key
    rw [sum_cut_parts] at hsum
    linarith

/-- Every `LP(G)`-feasible point is `LP(G, ∅)`-feasible. -/
lemma lptFeasible_empty (G : Graph V E) {x : E → ℝ} (hx : G.LPFeasible x) :
    G.LPTFeasible ∅ x :=
  ⟨hx.1, fun W hne hnu _ => hx.2 W hne hnu, crossing_ge G hx⟩

/-! ### Corollary 21 -/

/-- Corollary 21 (p. 17) is the case `T = ∅` of Theorem 20. Two bridges are needed:
every `LP(G)`-feasible point is `LP(G, ∅)`-feasible (`lptFeasible_empty`), and the
indicator vector of a 2-edge-connected spanning subgraph is `LP(G)`-feasible
(`lpFeasible_indicator`), which turns the LP bound into the edge-count bound. -/
theorem corollary_21 (G : Graph V E) (hG : G.IsTwoEdgeConnected) (M : Finset (Finset V))
    (hM : IsEardrum G M) (hP : ∀ f ∈ M, (PathsThrough G f).Nonempty) :
    (∀ x : E → ℝ, G.LPFeasible x → (Lmu G M : ℝ) ≤ ∑ e, x e) ∧
      ∀ F : Finset E, G.IsTwoECSpanning F → Lmu G M ≤ #F := by
  have h20 := theorem_20 G hG.1 ∅ (by simp) M hM (by simp) hP
  have hLP : ∀ x : E → ℝ, G.LPFeasible x → (Lmu G M : ℝ) ≤ ∑ e, x e := fun x hx =>
    h20.1 x (lptFeasible_empty G hx)
  refine ⟨hLP, fun F hF => ?_⟩
  have hbound := hLP _ (lpFeasible_indicator G F hF)
  rw [sum_indicator] at hbound
  exact_mod_cast hbound

end NicerEars.TwoEC

open Finset NicerEars.TwoEC

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : NicerEars.TwoEC.Graph V E) (hG : G.IsTwoEdgeConnected) (M : Finset (Finset V))
    (hM : NicerEars.TwoEC.IsEardrum G M)
    (hP : ∀ f ∈ M, (NicerEars.TwoEC.PathsThrough G f).Nonempty) :
    (∀ x : E → ℝ, G.LPFeasible x → (NicerEars.TwoEC.Lmu G M : ℝ) ≤ ∑ e, x e) ∧
      ∀ F : Finset E, G.IsTwoECSpanning F → NicerEars.TwoEC.Lmu G M ≤ #F :=
  NicerEars.TwoEC.corollary_21 G hG M hM hP
