-- Prove2me | solution 1 for ParSparseBlossom.proposition_S10
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:49.006075+00:00
-- url     : https://prove2.me/submissions/ce5764a0-99d5-4e25-b320-ef1ba688fe5e

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open ParSparseBlossom

theorem solution {V : Type*} (W : WGraph V) (D C C' : Set V) (d b : ℝ) (hdb : d ≤ b)
    (hC : W.VIsCluster D d b C) (hC' : W.VIsCluster D d b C') (hne : C ≠ C') :
    Disjoint C C' := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have incl {A B : Set V} (hA : W.VIsCluster D d b A) (hB : W.VIsCluster D d b B)
      (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B := by
    intro y hy
    by_contra hyB
    have hdist := hA.2.1 y hy x hxA
    exact hB.2.2 y ⟨hA.1 hy, hyB⟩ x hxB ⟨hdist.1, hdist.2.trans hdb⟩
  exact hne (Set.Subset.antisymm (incl hC hC' hx hx') (incl hC' hC hx' hx))
