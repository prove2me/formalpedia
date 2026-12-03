-- Prove2me | solution 1 for DetSpectralSparsify.Dense.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:56.676201+00:00
-- url     : https://prove2.me/submissions/6e428086-9c24-400c-bb62-62591e7a4122

import Definitions.hex_ec.hex_f0.Def_DetSpectralSparsify_Dense_Multigraph

set_option autoImplicit false

open Matrix
open DetSpectralSparsify.Dense
open scoped BigOperators

private theorem union_degree {n t : ℕ} (Gs : Fin t → Multigraph n) (v : Fin n) :
    (Multigraph.union Gs).deg v = ∑ i, (Gs i).deg v := by
  unfold Multigraph.deg Multigraph.union Multigraph.IsLoop
  simpa only [Fintype.sum_sigma] using!
    (Equiv.sum_comp
      (finSigmaFinEquiv (n := fun i : Fin t => (Gs i).m)).symm
      (fun e : (i : Fin t) × Fin (Gs i).m =>
        if (Gs e.1).src e.2 = (Gs e.1).dst e.2 then
          (if (Gs e.1).src e.2 = v then (Gs e.1).w e.2 else 0)
        else (if (Gs e.1).src e.2 = v then (Gs e.1).w e.2 else 0) +
          (if (Gs e.1).dst e.2 = v then (Gs e.1).w e.2 else 0)))

private theorem union_adjacency {n t : ℕ} (Gs : Fin t → Multigraph n) (u v : Fin n) :
    (Multigraph.union Gs).adj u v = ∑ i, (Gs i).adj u v := by
  unfold Multigraph.adj Multigraph.union Multigraph.IsLoop
  simpa only [Matrix.of_apply, Fintype.sum_sigma] using!
    (Equiv.sum_comp
      (finSigmaFinEquiv (n := fun i : Fin t => (Gs i).m)).symm
      (fun e : (i : Fin t) × Fin (Gs i).m =>
        if (Gs e.1).src e.2 = (Gs e.1).dst e.2 then
          (if (Gs e.1).src e.2 = u ∧ u = v then (Gs e.1).w e.2 else 0)
        else (if (Gs e.1).src e.2 = u ∧ (Gs e.1).dst e.2 = v then (Gs e.1).w e.2 else 0) +
          (if (Gs e.1).src e.2 = v ∧ (Gs e.1).dst e.2 = u then (Gs e.1).w e.2 else 0)))

private theorem union_laplacian {n t : ℕ} (Gs : Fin t → Multigraph n) :
    (Multigraph.union Gs).laplacian = ∑ i, (Gs i).laplacian := by
  ext u v
  simp only [Multigraph.laplacian, Multigraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.sum_apply, union_degree, union_adjacency]
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem solution {n t : ℕ} (ε : ℝ) (Gs Hs : Fin t → Multigraph n)
    (h : ∀ i, IsSpectralSparsifier ε (Gs i) (Hs i)) :
    IsSpectralSparsifier ε (Multigraph.union Gs) (Multigraph.union Hs) := by
  unfold IsSpectralSparsifier PSDLe at *
  simp only [union_laplacian]
  constructor
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Matrix.posSemidef_sum _ (fun i _ => (h i).1)
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Matrix.posSemidef_sum _ (fun i _ => (h i).2)
