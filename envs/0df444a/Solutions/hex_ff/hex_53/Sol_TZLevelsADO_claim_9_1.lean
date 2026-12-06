-- Prove2me | solution 1 for TZLevelsADO.claim_9_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:09:27.639675+00:00
-- url     : https://prove2.me/submissions/010cfeb1-8534-4814-bcfd-a242c7d221a3

import Mathlib
import Definitions.hex_8c.hex_70.Def_TZLevelsADO_Hierarchy

namespace TZLevelsADO

namespace TZLib

/-- Reverse a walk: reverse the list and flip each orientation. -/
def rev (G : Graph) (W : List (Fin G.m × Bool)) : List (Fin G.m × Bool) :=
  (W.map fun s => (s.1, !s.2)).reverse

theorem isWalk_append (G : Graph) :
    ∀ (W₁ W₂ : List (Fin G.m × Bool)) (u x v : Fin G.n),
      IsWalk G u x W₁ → IsWalk G x v W₂ → IsWalk G u v (W₁ ++ W₂)
  | [], W₂, u, x, v, h₁, h₂ => by
    simp only [IsWalk] at h₁
    subst h₁
    simpa using h₂
  | s :: W₁, W₂, u, x, v, h₁, h₂ => by
    obtain ⟨h1, h1'⟩ := h₁
    exact ⟨h1, isWalk_append G W₁ W₂ _ x v h1' h₂⟩

theorem isWalk_rev (G : Graph) :
    ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n), IsWalk G u v W → IsWalk G v u (rev G W)
  | [], u, v, h => by
    simp only [IsWalk] at h
    subst h
    simp [rev, IsWalk]
  | s :: W, u, v, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := isWalk_rev G W _ v h2
    have : rev G (s :: W) = rev G W ++ [(s.1, !s.2)] := by
      simp [rev]
    rw [this]
    refine isWalk_append G _ _ v (G.head s) u ih ?_
    refine ⟨?_, ?_⟩
    · cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]
    · show G.head (s.1, !s.2) = u
      rw [← h1]
      cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]

theorem walkLen_rev (G : Graph) (W : List (Fin G.m × Bool)) :
    walkLen G (rev G W) = walkLen G W := by
  simp [walkLen, rev, List.map_reverse, List.sum_reverse, Function.comp_def]

theorem walkLen_append (G : Graph) (W₁ W₂ : List (Fin G.m × Bool)) :
    walkLen G (W₁ ++ W₂) = walkLen G W₁ + walkLen G W₂ := by
  simp [walkLen, List.map_append, List.sum_append]

theorem walkLen_nonneg (G : Graph) (hw : G.PosWeights) (W : List (Fin G.m × Bool)) :
    0 ≤ walkLen G W := by
  unfold walkLen
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨s, _, rfl⟩ := hx
  exact (hw s.1).le

theorem dist_symm (G : Graph) (u v : Fin G.n) :
    TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  unfold TZLevelsADO.dist
  congr 1
  ext c
  constructor
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W u v hW, by rw [walkLen_rev, hc]⟩
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W v u hW, by rw [walkLen_rev, hc]⟩

theorem lens_nonempty (G : Graph) (hc : G.Connected) (u v : Fin G.n) :
    {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c}.Nonempty := by
  obtain ⟨W, hW⟩ := hc.2 u v
  exact ⟨walkLen G W, W, hW, rfl⟩

theorem lens_bdd (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) :
    BddBelow {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c} := by
  refine ⟨0, ?_⟩
  rintro c ⟨W, _, rfl⟩
  exact walkLen_nonneg G hw W

theorem dist_le_len (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) (W : List (Fin G.m × Bool))
    (hW : IsWalk G u v W) : TZLevelsADO.dist G u v ≤ walkLen G W :=
  csInf_le (lens_bdd G hw u v) ⟨W, hW, rfl⟩

theorem dist_tri (G : Graph) (hw : G.PosWeights) (hc : G.Connected) (u v w : Fin G.n) :
    TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u v + TZLevelsADO.dist G v w := by
  have h1 : TZLevelsADO.dist G u w - TZLevelsADO.dist G v w ≤ TZLevelsADO.dist G u v := by
    refine le_csInf (lens_nonempty G hc u v) ?_
    rintro c ⟨W₁, hW₁, rfl⟩
    have h2 : TZLevelsADO.dist G u w - walkLen G W₁ ≤ TZLevelsADO.dist G v w := by
      refine le_csInf (lens_nonempty G hc v w) ?_
      rintro c ⟨W₂, hW₂, rfl⟩
      have := dist_le_len G hw u w _ (isWalk_append G W₁ W₂ u v w hW₁ hW₂)
      rw [walkLen_append] at this
      linarith
    linarith
  linarith

theorem distToSet_eq (G : Graph) (X : Finset (Fin G.n)) (u w : Fin G.n) (hw : w ∈ X)
    (h : ∀ x ∈ X, TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u x) :
    distToSet G X u = ((TZLevelsADO.dist G u w : ℝ) : WithTop ℝ) := by
  unfold distToSet
  exact le_antisymm (Finset.inf_le hw)
    (Finset.le_inf fun x hx => WithTop.coe_le_coe.2 (h x hx))

theorem hier_mono {G : Graph} {k : ℕ} (A : Hierarchy G k) {i j : ℕ} (h : i ≤ j) :
    A.A j ⊆ A.A i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp
  | succ t ih => exact (A.mono _).trans (ih (by omega))

end TZLib

end TZLevelsADO

namespace TZLevelsADO

namespace TZLib

theorem isWalk_split (G : Graph) :
    ∀ (W₁ W₂ : List (Fin G.m × Bool)) (u v : Fin G.n),
      IsWalk G u v (W₁ ++ W₂) → ∃ x, IsWalk G u x W₁ ∧ IsWalk G x v W₂
  | [], W₂, u, v, h => ⟨u, rfl, by simpa using h⟩
  | s :: W₁, W₂, u, v, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x, hx1, hx2⟩ := isWalk_split G W₁ W₂ _ v h2
    exact ⟨x, ⟨h1, hx1⟩, hx2⟩

theorem split_exists (G : Graph) (Pf Pg : Fin G.n → Prop) :
    ∀ (W : List (Fin G.m × Bool)) (a v : Fin G.n), IsWalk G a v W → W ≠ [] → Pf a → Pg v →
      (∀ W₁ s W₂, W = W₁ ++ s :: W₂ → Pf (G.head s) ∨ Pg (G.head s)) →
      ∃ W₁ s W₂, W = W₁ ++ s :: W₂ ∧ Pf (G.tail s) ∧ Pg (G.head s)
  | [], _, _, _, hne, _, _, _ => absurd rfl hne
  | s :: W, a, v, hW, _, hf, hg, hor => by
    obtain ⟨h1, h2⟩ := hW
    by_cases hgs : Pg (G.head s)
    · exact ⟨[], s, W, rfl, h1 ▸ hf, hgs⟩
    · have hfs : Pf (G.head s) := (hor [] s W rfl).resolve_right hgs
      cases W with
      | nil =>
        simp only [IsWalk] at h2
        exact absurd (h2 ▸ hg) hgs
      | cons t W' =>
        obtain ⟨W₁, s', W₂, he, hf', hg'⟩ := split_exists G Pf Pg (t :: W') _ v h2
          (by simp) hfs hg (fun W₁ s' W₂ he => hor (s :: W₁) s' W₂ (by rw [he]; rfl))
        exact ⟨s :: W₁, s', W₂, by rw [he]; rfl, hf', hg'⟩

/-- On a shortest walk, every vertex `y` after an edge has `d(u,y) + d(y,v) ≤ d(u,v)`. -/
theorem on_shortest {G : Graph} (hw : G.PosWeights) (u v : Fin G.n)
    (W : List (Fin G.m × Bool)) (hW : IsShortestWalk G u v W) (W₁ W₂ : List (Fin G.m × Bool))
    (s : Fin G.m × Bool) (he : W = W₁ ++ s :: W₂) :
    TZLevelsADO.dist G u (G.head s) + TZLevelsADO.dist G (G.head s) v ≤ TZLevelsADO.dist G u v := by
  obtain ⟨hW, hlen⟩ := hW
  have he' : W = (W₁ ++ [s]) ++ W₂ := by rw [he]; simp
  rw [he'] at hW
  obtain ⟨x, hx1, hx2⟩ := isWalk_split G _ _ u v hW
  have hx : x = G.head s := by
    obtain ⟨y, hy1, hy2⟩ := isWalk_split G _ _ u x hx1
    obtain ⟨_, hy3⟩ := hy2
    simp only [IsWalk] at hy3
    exact hy3.symm
  subst hx
  have a1 := dist_le_len G hw _ _ _ hx1
  have a2 := dist_le_len G hw _ _ _ hx2
  have hl : walkLen G W = walkLen G (W₁ ++ [s]) + walkLen G W₂ := by
    rw [he', walkLen_append]
  linarith

theorem dist_self_le' (G : Graph) (hw : G.PosWeights) (a : Fin G.n) :
    TZLevelsADO.dist G a a ≤ 0 := by
  have := dist_le_len G hw a a [] (by simp [IsWalk])
  simpa [walkLen] using this

theorem nil_dist {G : Graph} (u v : Fin G.n) (hW : IsShortestWalk G u v []) :
    u = v ∧ TZLevelsADO.dist G u v = 0 := by
  obtain ⟨h1, h2⟩ := hW
  simp only [IsWalk] at h1
  refine ⟨h1, ?_⟩
  rw [← h2]
  simp [walkLen]

end TZLib

end TZLevelsADO

namespace TZLevelsADO

namespace TZLib

theorem claim_9_1_main {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ}
    (A : Hierarchy G k) (P : PivotChoice A) (u v : Fin G.n) (i : ℕ) (hi2 : 2 ≤ i) (hik : i < k)
    (h1 : P.h i u - P.h (i - 2) v > TZLevelsADO.dist G u v)
    (h2 : P.h (i - 1) v > P.h (i - 2) v)
    (h3 : P.h (i - 1) u ≤ P.h (i - 2) v + TZLevelsADO.dist G u v)
    (W : List (Fin G.m × Bool)) (hW : IsShortestWalk G u v W) :
    ∃ W₁ s W₂, W = W₁ ++ s :: W₂ ∧
      P.h i u - P.h (i - 1) (G.tail s) > TZLevelsADO.dist G u (G.tail s) ∧
      P.h (i - 1) (G.head s) - P.h (i - 2) v > TZLevelsADO.dist G (G.head s) v := by
  refine split_exists G (fun x => P.h i u - P.h (i - 1) x > TZLevelsADO.dist G u x)
    (fun y => P.h (i - 1) y - P.h (i - 2) v > TZLevelsADO.dist G y v) W u v hW.1 ?_ ?_ ?_ ?_
  · rintro rfl
    obtain ⟨rfl, hd⟩ := nil_dist u v hW
    rw [hd] at h3
    linarith
  · have := dist_self_le' G hw u
    show P.h i u - P.h (i - 1) u > TZLevelsADO.dist G u u
    linarith
  · have := dist_self_le' G hw v
    show P.h (i - 1) v - P.h (i - 2) v > TZLevelsADO.dist G v v
    linarith
  · intro W₁ s W₂ he
    have := on_shortest hw u v W hW W₁ W₂ s he
    by_contra hn
    push Not at hn
    obtain ⟨a, b⟩ := hn
    linarith

end TZLib

end TZLevelsADO

open TZLevelsADO in
theorem solution {G : Graph} (hw : G.PosWeights) (hc : G.Connected) {k : ℕ} (A : Hierarchy G k)
    (P : PivotChoice A) (u v : Fin G.n) (i : ℕ) (hi2 : 2 ≤ i) (hik : i < k)
    (h1 : P.h i u - P.h (i - 2) v > dist G u v)
    (h2 : P.h (i - 1) v > P.h (i - 2) v)
    (h3 : P.h (i - 1) u ≤ P.h (i - 2) v + dist G u v)
    (W : List (Fin G.m × Bool)) (hW : IsShortestWalk G u v W) :
    ∃ W₁ s W₂, W = W₁ ++ s :: W₂ ∧
      P.h i u - P.h (i - 1) (G.tail s) > dist G u (G.tail s) ∧
      P.h (i - 1) (G.head s) - P.h (i - 2) v > dist G (G.head s) v :=
  TZLib.claim_9_1_main hw hc A P u v i hi2 hik h1 h2 h3 W hW

#print axioms solution
