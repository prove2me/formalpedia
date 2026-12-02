-- Prove2me | solution 1 for RobustSpecClust.Lift.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:30.263054+00:00
-- url     : https://prove2.me/submissions/5dcbf764-eeec-43f5-b05d-c7af03124bb5

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

private theorem pad_factor {I J K : Type*} [Fintype J] [Fintype K]
    (e : J ↪ K) (B : Matrix I J ℝ) :
    ∃ G : Matrix I K ℝ, B * B.transpose = G * G.transpose := by
  classical
  let G : Matrix I K ℝ := fun i k =>
    if h : k ∈ Set.range e then B i (Classical.choose h) else 0
  have he (i : I) (j : J) : G i (e j) = B i j := by
    dsimp [G]
    rw [dif_pos (show e j ∈ Set.range e from ⟨j, rfl⟩)]
    congr 1
    exact e.injective (Classical.choose_spec (show e j ∈ Set.range e from ⟨j, rfl⟩))
  refine ⟨G, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Fintype.sum_of_injective e e.injective
    (fun a => B i a * B j a) (fun k => G i k * G j k)
    (fun k hk => by simp only [G, dif_neg hk, zero_mul]) (fun a => by rw [he, he])

theorem solution {N r : ℕ} (X : Matrix (Fin N) (Fin N) ℝ)
    (hpsd : X.PosSemidef) (hrank : X.rank ≤ r) :
    ∃ G : Matrix (Fin N) (Fin r) ℝ, X = G * G.transpose ∧ G.rank = X.rank := by
  classical
  let lam := hpsd.isHermitian.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := hpsd.isHermitian.eigenvectorUnitary
  let J := {k : Fin N // lam k ≠ 0}
  have hcard : Fintype.card J ≤ Fintype.card (Fin r) := by
    change Fintype.card {k : Fin N // hpsd.isHermitian.eigenvalues k ≠ 0} ≤
      Fintype.card (Fin r)
    rw [← hpsd.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_fin]
    exact hrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let B : Matrix (Fin N) J ℝ := fun i k => U i k.1 * Real.sqrt (lam k.1)
  have hentry (i j : Fin N) : X i j = ∑ k, U i k * lam k * U j k := by
    have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j)
      hpsd.isHermitian.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.mul_diagonal,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
  have hXB : X = B * B.transpose := by
    ext i j
    rw [hentry]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum : (∑ k : J, U i k.1 * lam k.1 * U j k.1) =
        ∑ k : Fin N, U i k * lam k * U j k := by
      refine Fintype.sum_of_injective (fun k : J => k.1) Subtype.val_injective
        (fun k : J => U i k.1 * lam k.1 * U j k.1)
        (fun k : Fin N => U i k * lam k * U j k) ?_ (fun _ => rfl)
      intro k hk
      have hz : lam k = 0 := by
        by_contra hn
        exact hk ⟨⟨k, hn⟩, rfl⟩
      simp [hz]
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [B]
    have hs := Real.sq_sqrt (hpsd.eigenvalues_nonneg k.1)
    change (Real.sqrt (lam k.1)) ^ 2 = lam k.1 at hs
    rw [show U i k.1 * Real.sqrt (lam k.1) * (U j k.1 * Real.sqrt (lam k.1)) =
      U i k.1 * (Real.sqrt (lam k.1)) ^ 2 * U j k.1 by ring, hs]
  obtain ⟨G, hG⟩ := pad_factor e B
  refine ⟨G, hXB.trans hG, ?_⟩
  rw [hXB, hG]
  simpa using (Matrix.rank_self_mul_conjTranspose G).symm

#print axioms solution
