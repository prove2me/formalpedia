-- Prove2me | Theorems.hex_1a.hex_8b.Thm_MindUploadOpen_MinimalSimplicial_mutual_minors_isomorphic
-- name    : MindUploadOpen.MinimalSimplicial.mutual_minors_isomorphic
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:08:48.846874+00:00
-- url     : https://prove2.me/theorems/1a8be726-e344-592b-8f72-bf92f8be7197
-- title:
--   Proposition 4.3.3 — From mutual minor relation to isomorphism
-- statement:
--   If two finite neural codes containing the empty set are minors of each other, then there is a bijection between them such that both the map and its inverse are morphisms.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Antisymmetry assertion in Proposition 4.3.3 and its proof. This is the antisymmetry up to isomorphism component, not a restatement of reflexivity and transitivity.

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

theorem MindUploadOpen.MinimalSimplicial.mutual_minors_isomorphic
    (n m : ℕ) (C : Code n) (D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hCD : IsMinor C D) (hDC : IsMinor D C) :
    CodeIsomorphic C D := by
  sorry
