-- Prove2me | solution 1 for CompactRouting.Labeled.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:39.662301+00:00
-- url     : https://prove2.me/submissions/3262a98f-e87d-4615-9cb8-54905941fdf2

import Mathlib
import Definitions.hex_fd.hex_f3.Def_CompactRouting_Labeled_Scheme
import Definitions.hex_ab.hex_1a.Def_CompactRouting_Labeled_Tables

open TZLevelsADO CompactRouting.Labeled

private lemma reverseOnto (G : Graph) {u v x : Fin G.n} {W R : List (Fin G.m × Bool)}
    (hW : IsWalk G u v W) (hR : IsWalk G u x R) :
    ∃ V, IsWalk G v x V ∧ walkLen G V = walkLen G W + walkLen G R := by
  induction W generalizing u R with
  | nil =>
    change u = v at hW
    subst u
    exact ⟨R, hR, by simp [walkLen]⟩
  | cons s W ih =>
    rw [IsWalk] at hW
    let t := (s.1, !s.2)
    have ⟨ht, hh⟩ : G.tail t = G.head s ∧ G.head t = G.tail s := by
      cases hs : s.2 <;> simp [t, Graph.tail, Graph.head, hs]
    have hR' : IsWalk G (G.head s) x (t :: R) := by
      rw [IsWalk, hh, hW.1]
      exact ⟨ht, hR⟩
    obtain ⟨V, hv, hl⟩ := ih hW.2 hR'
    refine ⟨V, hv, hl.trans ?_⟩
    simp only [walkLen, List.map_cons, List.sum_cons, t]
    ac_rfl

private lemma reverseLength (G : Graph) (u v : Fin G.n) (c : ℝ)
    (h : ∃ W, IsWalk G u v W ∧ walkLen G W = c) :
    ∃ W, IsWalk G v u W ∧ walkLen G W = c := by
  obtain ⟨W, hw, rfl⟩ := h
  obtain ⟨V, hv, hl⟩ := reverseOnto G hw (show IsWalk G u u [] from rfl)
  exact ⟨V, hv, by simpa [walkLen] using hl⟩

private lemma walkDistSymm (G : Graph) (u v : Fin G.n) :
    TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  unfold TZLevelsADO.dist
  apply congrArg sInf
  ext c
  exact ⟨reverseLength G u v c, reverseLength G v u c⟩

theorem solution (G : Graph) (hS : IsSimple G) (hW : G.PosWeights) (hC : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (tl : Fin G.n → Fin G.n → List Bool) :
    ∀ w z : Fin G.n, z ∈ cluster A w → (vid w, tl w z) ∈ (tableOf A p tl z).bunchPart := by
  clear hS hW hC hk
  intro w z hz
  have hw : w ∈ A.A (topLevel A w) :=
    Nat.findGreatest_spec (P := fun i => w ∈ A.A i) (Nat.zero_le k) (by simp [A.zero])
  have hi : topLevel A w < k := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P := fun i => w ∈ A.A i) k) ?_
    intro he
    rw [he, A.last] at hw
    exact Finset.notMem_empty w hw
  simp only [cluster, clusterAt, clusterOf, Finset.mem_filter] at hz
  rw [walkDistSymm G w z] at hz
  have hb : w ∈ bunch A z := by
    simp only [bunch, Finset.mem_biUnion, Finset.mem_range, bunchAt, Finset.mem_filter]
    exact ⟨topLevel A w, hi, hw, hz.2⟩
  simp only [tableOf, List.mem_map, Finset.mem_toList]
  exact ⟨w, hb, rfl⟩
