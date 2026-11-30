-- Prove2me | solution 1 for LefebvreVariations.lovasz_hamiltonian_six_vertices
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:54:16.969943+00:00
-- url     : https://prove2.me/submissions/6e4ecd1e-af3a-4fe2-a034-48a121298ca8

import Mathlib

/-!
Informal proof. An automorphism `φ` with `φ 0 = u` maps the neighbours of `0` bijectively onto
the neighbours of `u`, so `G` is regular. Encode `G` by the 15 Booleans `b_ij = [G.Adj i j]`
(`i < j`). A kernel check walks the 2^15 assignments, cutting a branch as soon as a vertex whose
row is complete has a degree different from vertex 0. At each regular leaf it checks: if every
Boolean colouring `s` of the vertices that is constant along edges is constant, then a
Hamiltonian path `p0, …, p5` exists (searched by `decide`). Connectedness of `G` gives the first
condition (a colouring constant along edges is constant along walks).
-/

def lhA6 (l : List Bool) (i j : Fin 6) : Bool :=
  if i.val < j.val then l.getD (i.val * (11 - i.val) / 2 + j.val - i.val - 1) false
  else if j.val < i.val then l.getD (j.val * (11 - j.val) / 2 + i.val - j.val - 1) false
  else false

def lhDg6 (x0 x1 x2 x3 x4 x5 : Bool) : ℕ :=
  x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat

abbrev lhConn6 (A : Fin 6 → Fin 6 → Bool) : Prop :=
  ∀ s0 s1 s2 s3 s4 s5 : Bool,
    (∀ i j : Fin 6, A i j = true → ![s0, s1, s2, s3, s4, s5] i = ![s0, s1, s2, s3, s4, s5] j) →
    s0 = s1 ∧ s0 = s2 ∧ s0 = s3 ∧ s0 = s4 ∧ s0 = s5

abbrev lhHam6 (A : Fin 6 → Fin 6 → Bool) : Prop :=
  ∃ p0 p1 : Fin 6, A p0 p1 = true ∧
    ∃ p2 : Fin 6, A p1 p2 = true ∧ p2 ≠ p0 ∧
    ∃ p3 : Fin 6, A p2 p3 = true ∧ p3 ≠ p0 ∧ p3 ≠ p1 ∧
    ∃ p4 : Fin 6, A p3 p4 = true ∧ p4 ≠ p0 ∧ p4 ≠ p1 ∧ p4 ≠ p2 ∧
    ∃ p5 : Fin 6, A p4 p5 = true ∧ p5 ≠ p0 ∧ p5 ≠ p1 ∧ p5 ≠ p2 ∧ p5 ≠ p3

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem lhCore6 : ∀ b01 b02 b03 b04 b05 b12 b13 b14 b15 : Bool,
    lhDg6 b01 false b12 b13 b14 b15 = lhDg6 false b01 b02 b03 b04 b05 →
    ∀ b23 b24 b25 : Bool,
    lhDg6 b02 b12 false b23 b24 b25 = lhDg6 false b01 b02 b03 b04 b05 →
    ∀ b34 b35 : Bool,
    lhDg6 b03 b13 b23 false b34 b35 = lhDg6 false b01 b02 b03 b04 b05 →
    ∀ b45 : Bool,
    lhDg6 b04 b14 b24 b34 false b45 = lhDg6 false b01 b02 b03 b04 b05 →
    lhDg6 b05 b15 b25 b35 b45 false = lhDg6 false b01 b02 b03 b04 b05 →
    lhConn6 (lhA6 [b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45]) →
    lhHam6 (lhA6 [b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45]) := by
  decide +kernel

theorem solution (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htrans : ∀ u v : Fin 6, ∃ φ : Fin 6 ≃ Fin 6,
      φ u = v ∧ ∀ a b : Fin 6, G.Adj a b ↔ G.Adj (φ a) (φ b)) :
    ∃ path : List (Fin 6), path.Nodup ∧
      path.length = Fintype.card (Fin 6) ∧
      List.Chain' G.Adj path := by
  let l : List Bool := [decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
    decide (G.Adj 0 4), decide (G.Adj 0 5), decide (G.Adj 1 2), decide (G.Adj 1 3),
    decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 2 3), decide (G.Adj 2 4),
    decide (G.Adj 2 5), decide (G.Adj 3 4), decide (G.Adj 3 5), decide (G.Adj 4 5)]
  have hB : ∀ i j : Fin 6, lhA6 l i j = decide (G.Adj i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lhA6, l] <;> exact G.adj_comm _ _
  have hdeg : ∀ i : Fin 6, lhDg6 (lhA6 l i 0) (lhA6 l i 1) (lhA6 l i 2) (lhA6 l i 3)
      (lhA6 l i 4) (lhA6 l i 5) = (Finset.univ.filter (G.Adj i)).card := by
    intro i
    rw [Finset.card_filter, Fin.sum_univ_six]
    simp only [hB, lhDg6, Bool.toNat, Bool.cond_decide]
  have hreg : ∀ u : Fin 6, (Finset.univ.filter (G.Adj u)).card =
      (Finset.univ.filter (G.Adj 0)).card := by
    intro u
    obtain ⟨φ, hφu, hφ⟩ := htrans 0 u
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    subst hφu
    exact (Fintype.card_congr (φ.subtypeEquiv (fun a => hφ 0 a))).symm
  have key : ∀ i : Fin 6, lhDg6 (lhA6 l i 0) (lhA6 l i 1) (lhA6 l i 2) (lhA6 l i 3)
      (lhA6 l i 4) (lhA6 l i 5) = lhDg6 (lhA6 l 0 0) (lhA6 l 0 1) (lhA6 l 0 2) (lhA6 l 0 3)
      (lhA6 l 0 4) (lhA6 l 0 5) := by
    intro i; rw [hdeg, hdeg, hreg]
  have hc : lhConn6 (lhA6 l) := by
    intro s0 s1 s2 s3 s4 s5 hs
    let s : Fin 6 → Bool := ![s0, s1, s2, s3, s4, s5]
    have hwalk : ∀ u v : Fin 6, G.Reachable u v → s u = s v := by
      intro u v ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hs _ _ (by rw [hB]; exact decide_eq_true h)).trans ih
    exact ⟨hwalk 0 1 (hconn 0 1), hwalk 0 2 (hconn 0 2), hwalk 0 3 (hconn 0 3),
      hwalk 0 4 (hconn 0 4), hwalk 0 5 (hconn 0 5)⟩
  obtain ⟨p0, p1, h01, p2, h12, h20, p3, h23, h30, h31, p4, h34, h40, h41, h42,
    p5, h45, h50, h51, h52, h53⟩ : lhHam6 (lhA6 l) :=
    lhCore6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
      (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (key 1) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (key 2) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (key 3)
      (decide (G.Adj 4 5)) (key 4) (key 5) hc
  rw [hB] at h01 h12 h23 h34 h45
  have a01 := of_decide_eq_true h01
  have a12 := of_decide_eq_true h12
  have a23 := of_decide_eq_true h23
  have a34 := of_decide_eq_true h34
  have a45 := of_decide_eq_true h45
  refine ⟨[p0, p1, p2, p3, p4, p5], ?_, by simp, ?_⟩
  · have n01 := G.ne_of_adj a01
    have n12 := G.ne_of_adj a12
    have n23 := G.ne_of_adj a23
    have n34 := G.ne_of_adj a34
    have n45 := G.ne_of_adj a45
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or]
    refine ⟨⟨n01, Ne.symm h20, Ne.symm h30, Ne.symm h40, Ne.symm h50⟩,
      ⟨n12, Ne.symm h31, Ne.symm h41, Ne.symm h51⟩, ⟨n23, Ne.symm h42, Ne.symm h52⟩,
      ⟨n34, Ne.symm h53⟩, n45, not_false⟩
  · exact .cons_cons a01 (.cons_cons a12 (.cons_cons a23 (.cons_cons a34
      (.cons_cons a45 (.singleton _)))))
