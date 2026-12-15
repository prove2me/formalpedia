-- Prove2me | solution 1 for MinorFreeOracle.LinearSpace.lemma_40
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:19:27.975213+00:00
-- url     : https://prove2.me/submissions/da856e63-83d0-41e9-9904-5db427fd1294

import Mathlib
import Definitions.hex_98.hex_5c.Def_MinorFreeOracle_LinearSpace_CopyExpansion

namespace MinorFreeOracle.LinearSpace
open TZLevelsADO

theorem walk_append (G : Graph) : ∀ (W1 W2 : List (Fin G.m × Bool)) (u v w : Fin G.n),
    IsWalk G u v W1 → IsWalk G v w W2 → IsWalk G u w (W1 ++ W2) := by
  intro W1
  induction W1 with
  | nil => intro W2 u v w h1 h2; simp only [IsWalk] at h1; subst h1; simpa using h2
  | cons s W ih =>
    intro W2 u v w h1 h2
    simp only [IsWalk] at h1
    exact ⟨h1.1, ih W2 _ v w h1.2 h2⟩

def Qw (G : Graph) (c : ℝ) (u v : Fin G.n) : Prop := ∃ W, IsWalk G u v W ∧ walkLen G W = c

theorem Qw_refl (G : Graph) (u : Fin G.n) : Qw G 0 u u := ⟨[], rfl, by simp [walkLen]⟩

theorem Qw_trans (G : Graph) {c d : ℝ} {u v w : Fin G.n} (h1 : Qw G c u v) (h2 : Qw G d v w) :
    Qw G (c + d) u w := by
  obtain ⟨W1, a1, b1⟩ := h1
  obtain ⟨W2, a2, b2⟩ := h2
  exact ⟨W1 ++ W2, walk_append G _ _ _ _ _ a1 a2, by simp [walkLen, ← b1, ← b2] at *⟩

theorem Qw_edge (G : Graph) (e : Fin G.m) :
    Qw G (G.wt e) (G.src e) (G.dst e) ∧ Qw G (G.wt e) (G.dst e) (G.src e) := by
  constructor
  · exact ⟨[(e, false)], by simp [IsWalk, Graph.tail, Graph.head], by simp [walkLen]⟩
  · exact ⟨[(e, true)], by simp [IsWalk, Graph.tail, Graph.head], by simp [walkLen]⟩

noncomputable section
namespace CopyExpansion
variable {G : Graph} (D : CopyExpansion G) (K : D.Subdivision)

def eV : D.Vertex K ≃ Fin (Fintype.card (D.Vertex K)) := by classical exact Fintype.equivFin _
def eE : D.Edge K ≃ Fin (Fintype.card (D.Edge K)) := by classical exact Fintype.equivFin _

theorem graph_src (e : D.Edge K) : (D.graph K).src (D.eE K e) = D.eV K (D.edgeSrc K e) := by
  classical
  simp [eE, eV, graph]
theorem graph_dst (e : D.Edge K) : (D.graph K).dst (D.eE K e) = D.eV K (D.edgeDst K e) := by
  classical
  simp [eE, eV, graph]
theorem graph_wt (e : D.Edge K) : (D.graph K).wt (D.eE K e) = D.edgeWeight K e := by
  classical
  simp [eE, eV, graph]
theorem proj_eq (a : Fin (D.graph K).n) : D.projection K a = D.original K ((D.eV K).symm a) := by
  classical
  simp [eV, projection]

def Qv (c : ℝ) (x y : D.Vertex K) : Prop := Qw (D.graph K) c (D.eV K x) (D.eV K y)

theorem Qv_refl (x : D.Vertex K) : D.Qv K 0 x x := Qw_refl _ _
theorem Qv_trans {c d : ℝ} {x y z : D.Vertex K} (h1 : D.Qv K c x y) (h2 : D.Qv K d y z) :
    D.Qv K (c + d) x z := Qw_trans _ h1 h2

theorem Qv_edge (e : D.Edge K) :
    D.Qv K (D.edgeWeight K e) (D.edgeSrc K e) (D.edgeDst K e) ∧
    D.Qv K (D.edgeWeight K e) (D.edgeDst K e) (D.edgeSrc K e) := by
  constructor
  · refine ⟨[(D.eE K e, false)], ?_, ?_⟩
    · simp [IsWalk, Graph.tail, Graph.head, graph_src, graph_dst]
      exact ⟨rfl, rfl⟩
    · simp [walkLen, graph_wt]
  · refine ⟨[(D.eE K e, true)], ?_, ?_⟩
    · simp [IsWalk, Graph.tail, Graph.head, graph_src, graph_dst]
      exact ⟨rfl, rfl⟩
    · simp [walkLen, graph_wt]


theorem link_o (ue : D.UnsplitEdge) :
    D.Qv K (D.weight ue) (.inl (D.orientedStart K ue)) (.inl (D.orientedFinish K ue)) ∧
    D.Qv K (D.weight ue) (.inl (D.orientedFinish K ue)) (.inl (D.orientedStart K ue)) := by
  by_cases h : K.split ue = true
  · let se : D.SplitEdge K := ⟨ue, h⟩
    have h1 := D.Qv_edge K (.inr (se, false))
    have h2 := D.Qv_edge K (.inr (se, true))
    simp only [edgeSrc, edgeDst, edgeWeight, Bool.false_eq_true, if_false, if_true] at h1 h2
    have e1 : D.weight se.val = D.weight ue := rfl
    constructor
    · have := D.Qv_trans K h1.1 h2.1
      simpa [e1] using this
    · have := D.Qv_trans K h2.2 h1.2
      simpa [e1] using this
  · have h' : K.split ue = false := by simpa using h
    have h1 := D.Qv_edge K (.inl ⟨ue, h'⟩)
    simpa [edgeSrc, edgeDst, edgeWeight] using h1

theorem link (ue : D.UnsplitEdge) :
    D.Qv K (D.weight ue) (.inl (D.start ue)) (.inl (D.finish ue)) ∧
    D.Qv K (D.weight ue) (.inl (D.finish ue)) (.inl (D.start ue)) := by
  have := D.link_o K ue
  by_cases hb : K.backwards ue = true
  · simp only [orientedStart, orientedFinish, hb, if_true] at this
    exact ⟨this.2, this.1⟩
  · simp only [orientedStart, orientedFinish, hb, if_false] at this
    exact this


def cor (v : Fin G.n) (i : ℕ) : D.Vertex K :=
  .inl ⟨v, ⟨i % (D.extra v + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩

theorem cor_step (v : Fin G.n) (hv : 0 < D.extra v) (n : ℕ) :
    D.Qv K 0 (D.cor K v n) (D.cor K v (n + 1)) ∧ D.Qv K 0 (D.cor K v (n + 1)) (D.cor K v n) := by
  let z : D.Connector := ⟨⟨v, ⟨n % (D.extra v + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩, hv⟩
  have h := D.link K (.inr z)
  have e1 : D.cor K v n = .inl (D.start (.inr z)) := rfl
  have e2 : D.cor K v (n + 1) = .inl (D.finish (.inr z)) := by
    simp only [cor, finish, z]
    congr 3
    exact (Nat.mod_add_mod _ _ _).symm
  rw [e1, e2]
  simpa [weight] using h

theorem cor_cyc (v : Fin G.n) (hv : 0 < D.extra v) (n d : ℕ) :
    D.Qv K 0 (D.cor K v n) (D.cor K v (n + d)) := by
  induction d with
  | zero => exact D.Qv_refl K _
  | succ d ih =>
    have := D.Qv_trans K ih (D.cor_step K v hv (n + d)).1
    simpa [← add_assoc] using this

theorem corner_conn (v : Fin G.n) (i j : Fin (D.extra v + 1)) :
    D.Qv K 0 (.inl ⟨v, i⟩) (.inl ⟨v, j⟩) := by
  by_cases hv : 0 < D.extra v
  · have h := D.cor_cyc K v hv i.val (j.val + (D.extra v + 1 - i.val))
    have e1 : D.cor K v i.val = .inl ⟨v, i⟩ := by
      simp [cor, Nat.mod_eq_of_lt i.isLt]
    have e2 : D.cor K v (i.val + (j.val + (D.extra v + 1 - i.val))) = .inl ⟨v, j⟩ := by
      simp only [cor]
      congr 3
      have : i.val + (j.val + (D.extra v + 1 - i.val)) = j.val + (D.extra v + 1) := by
        have := i.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rwa [e1, e2] at h
  · have h0 : D.extra v = 0 := by omega
    have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst this
    exact D.Qv_refl K _

def rep : D.Vertex K → D.Corner
  | .inl c => c
  | .inr se => D.orientedFinish K se.val

theorem rep_orig (x : D.Vertex K) : (D.rep K x).1 = D.original K x := by
  cases x <;> rfl

theorem to_rep (x : D.Vertex K) :
    D.Qv K 0 x (.inl (D.rep K x)) ∧ D.Qv K 0 (.inl (D.rep K x)) x := by
  cases x with
  | inl c => exact ⟨D.Qv_refl K _, D.Qv_refl K _⟩
  | inr se =>
    have h := D.Qv_edge K (.inr (se, true))
    simpa [edgeSrc, edgeDst, edgeWeight, rep] using h

theorem fiber (x y : D.Vertex K) (h : D.original K x = D.original K y) : D.Qv K 0 x y := by
  have h1 := (D.to_rep K x).1
  have h2 := (D.to_rep K y).2
  have h3 : D.Qv K 0 (.inl (D.rep K x)) (.inl (D.rep K y)) := by
    have hx := D.rep_orig K x
    have hy := D.rep_orig K y
    have hxy : (D.rep K x).1 = (D.rep K y).1 := hx.trans (h.trans hy.symm)
    generalize D.rep K x = cx at hxy
    generalize D.rep K y = cy at hxy
    obtain ⟨v, i⟩ := cx
    obtain ⟨w, j⟩ := cy
    have hvw : v = w := hxy
    subst hvw
    exact D.corner_conn K v i j
  simpa using D.Qv_trans K (D.Qv_trans K h1 h3) h2


theorem proj_eV (x : D.Vertex K) : D.projection K (D.eV K x) = D.original K x := by
  exact (proj_eq D K (D.eV K x)).trans (congrArg (D.original K) ((D.eV K).symm_apply_apply x))

theorem unsplit_proj (ue : D.UnsplitEdge) :
    Qw G (D.weight ue) (D.start ue).1 (D.finish ue).1 ∧
    Qw G (D.weight ue) (D.finish ue).1 (D.start ue).1 := by
  cases ue with
  | inl l => exact Qw_edge G l.1
  | inr z =>
    have : (D.finish (.inr z)).1 = (D.start (.inr z)).1 := rfl
    rw [this]
    exact ⟨Qw_refl G _, Qw_refl G _⟩

theorem oriented_proj (ue : D.UnsplitEdge) :
    Qw G (D.weight ue) (D.orientedStart K ue).1 (D.orientedFinish K ue).1 ∧
    Qw G (D.weight ue) (D.orientedFinish K ue).1 (D.orientedStart K ue).1 := by
  have := D.unsplit_proj ue
  by_cases hb : K.backwards ue = true
  · simp only [orientedStart, orientedFinish, hb, if_true]
    exact ⟨this.2, this.1⟩
  · simp only [orientedStart, orientedFinish, hb, if_false]
    exact this

theorem proj_step (e : D.Edge K) :
    Qw G (D.edgeWeight K e) (D.original K (D.edgeSrc K e)) (D.original K (D.edgeDst K e)) ∧
    Qw G (D.edgeWeight K e) (D.original K (D.edgeDst K e)) (D.original K (D.edgeSrc K e)) := by
  rcases e with k | ⟨se, b⟩
  · simpa [edgeSrc, edgeDst, edgeWeight, original] using D.oriented_proj K k.val
  · cases b
    · simpa [edgeSrc, edgeDst, edgeWeight, original] using D.oriented_proj K se.val
    · simp only [edgeSrc, edgeDst, edgeWeight, original, if_true]
      exact ⟨Qw_refl G _, Qw_refl G _⟩

theorem walk_proj : ∀ (W : List (Fin (D.graph K).m × Bool)) (a b : Fin (D.graph K).n),
    IsWalk (D.graph K) a b W →
    Qw G (walkLen (D.graph K) W) (D.projection K a) (D.projection K b) := by
  intro W
  induction W with
  | nil =>
    intro a b h
    simp only [IsWalk] at h
    subst h
    simpa [walkLen] using Qw_refl G _
  | cons s W ih =>
    intro a b h
    simp only [IsWalk] at h
    obtain ⟨h1, h2⟩ := h
    have ih' := ih _ _ h2
    obtain ⟨e', o⟩ := s
    obtain ⟨e, rfl⟩ := (D.eE K).surjective e'
    have pS : D.projection K ((D.graph K).src (D.eE K e)) = D.original K (D.edgeSrc K e) :=
      (congrArg (D.projection K) (graph_src D K e)).trans (proj_eV D K _)
    have pD : D.projection K ((D.graph K).dst (D.eE K e)) = D.original K (D.edgeDst K e) :=
      (congrArg (D.projection K) (graph_dst D K e)).trans (proj_eV D K _)
    have key : Qw G (D.edgeWeight K e) (D.projection K a) (D.projection K ((D.graph K).head (D.eE K e, o))) := by
      have hp := D.proj_step K e
      cases o
      · simp only [Graph.tail, Graph.head, Bool.false_eq_true, if_false] at h1 ⊢
        subst h1
        rw [pS, pD]
        exact hp.1
      · simp only [Graph.tail, Graph.head, if_true] at h1 ⊢
        subst h1
        rw [pS, pD]
        exact hp.2
    have := Qw_trans G key ih'
    have e2 : walkLen (D.graph K) ((D.eE K e, o) :: W) = D.edgeWeight K e + walkLen (D.graph K) W := by
      simp [walkLen, graph_wt]
    rw [e2]
    exact this

theorem lift_edge (e : Fin G.m) :
    (∀ x : D.Vertex K, D.original K x = G.src e → ∃ y, D.original K y = G.dst e ∧ D.Qv K (G.wt e) x y) ∧
    (∀ x : D.Vertex K, D.original K x = G.dst e → ∃ y, D.original K y = G.src e ∧ D.Qv K (G.wt e) x y) := by
  let ue : D.UnsplitEdge := .inl ⟨e, 0⟩
  have hl := D.link K ue
  constructor
  · intro x hx
    refine ⟨.inl (D.finish ue), rfl, ?_⟩
    have h0 := D.fiber K x (.inl (D.start ue)) hx
    simpa [weight, ue] using D.Qv_trans K h0 hl.1
  · intro x hx
    refine ⟨.inl (D.start ue), rfl, ?_⟩
    have h0 := D.fiber K x (.inl (D.finish ue)) hx
    simpa [weight, ue] using D.Qv_trans K h0 hl.2

theorem walk_lift : ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n), IsWalk G u v W →
    ∀ x : D.Vertex K, D.original K x = u →
    ∃ y, D.original K y = v ∧ D.Qv K (walkLen G W) x y := by
  intro W
  induction W with
  | nil =>
    intro u v h x hx
    simp only [IsWalk] at h
    subst h
    exact ⟨x, hx, by simpa [walkLen] using D.Qv_refl K x⟩
  | cons s W ih =>
    intro u v h x hx
    simp only [IsWalk] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e, o⟩ := s
    have step : ∃ y1, D.original K y1 = G.head (e, o) ∧ D.Qv K (G.wt e) x y1 := by
      cases o
      · simp only [Graph.tail, Graph.head, Bool.false_eq_true, if_false] at h1 ⊢
        exact (D.lift_edge K e).1 x (hx.trans h1.symm)
      · simp only [Graph.tail, Graph.head, if_true] at h1 ⊢
        exact (D.lift_edge K e).2 x (hx.trans h1.symm)
    obtain ⟨y1, hy1, q1⟩ := step
    obtain ⟨y, hy, q2⟩ := ih _ _ h2 y1 hy1
    refine ⟨y, hy, ?_⟩
    have := D.Qv_trans K q1 q2
    simpa [walkLen] using this


end CopyExpansion
end
end MinorFreeOracle.LinearSpace

open MinorFreeOracle.LinearSpace

theorem solution (G : TZLevelsADO.Graph) (hconn : G.Connected)
    (hnonneg : ∀ e, 0 ≤ G.wt e) (D : CopyExpansion G) (K : D.Subdivision) :
    Function.Surjective (D.projection K) ∧
    ∀ (s t : Fin G.n) (sbar tbar : Fin (D.graph K).n),
      D.projection K sbar = s → D.projection K tbar = t →
      TZLevelsADO.dist G s t = TZLevelsADO.dist (D.graph K) sbar tbar := by
  refine ⟨?_, ?_⟩
  · intro v
    exact ⟨D.eV K (.inl ⟨v, 0⟩), D.proj_eV K _⟩
  · intro s t sb tb hs ht
    have hx : D.eV K ((D.eV K).symm sb) = sb := (D.eV K).apply_symm_apply sb
    have hy : D.eV K ((D.eV K).symm tb) = tb := (D.eV K).apply_symm_apply tb
    have hox : D.original K ((D.eV K).symm sb) = s := (D.proj_eq K sb).symm.trans hs
    have hoy : D.original K ((D.eV K).symm tb) = t := (D.proj_eq K tb).symm.trans ht
    unfold TZLevelsADO.dist
    congr 1
    ext c
    constructor
    · rintro ⟨W, hW, hc⟩
      obtain ⟨y, hy1, q⟩ := D.walk_lift K W s t hW _ hox
      have f := D.fiber K y _ (hy1.trans hoy.symm)
      have q2 := D.Qv_trans K q f
      rw [hc, add_zero] at q2
      obtain ⟨W', h', hl⟩ := q2
      rw [hx, hy] at h'
      exact ⟨W', h', hl⟩
    · rintro ⟨W', h', hl⟩
      have := D.walk_proj K W' sb tb h'
      rw [hs, ht, hl] at this
      exact this
