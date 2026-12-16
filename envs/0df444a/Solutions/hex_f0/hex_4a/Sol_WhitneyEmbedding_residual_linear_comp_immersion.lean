-- Prove2me | solution 1 for WhitneyEmbedding.residual_linear_comp_immersion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:48:01.585872+00:00
-- url     : https://prove2.me/submissions/63c667f7-3b07-4e4e-bd4e-b7ebe1b1f26b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_aa.hex_8b.Thm_WhitneyEmbedding_immersion_bad_linear_maps_lower_dim_cover
import Theorems.hex_32.hex_42.Thm_WhitneyEmbedding_residual_compl_iUnion_image_of_finrank_lt
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∀ᶠ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))
      in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ x, Injective (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) := by
  by_cases hNk : N * k = 0
  · -- degenerate case: every tangent space of `M` is trivial
    refine Eventually.of_forall fun L x => ?_
    intro a b _
    rcases Nat.mul_eq_zero.mp hNk with hN | hk0
    · subst hN
      exact hGd x (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    · have hn0 : n = 0 := by omega
      subst hn0
      exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b
  · obtain ⟨f, U, K, hU, hK, hKU, hf, hcov⟩ :=
      WhitneyEmbedding.immersion_bad_linear_maps_lower_dim_cover n N G hG hGd k hk
    have hH : finrank ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) = N * k := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin N)) (F' := EuclideanSpace ℝ (Fin k))).finrank_eq,
        Module.finrank_linearMap, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N * k - 1))) <
        finrank ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) := by
      rw [hH, finrank_euclideanSpace_fin]; omega
    filter_upwards [WhitneyEmbedding.residual_compl_iUnion_image_of_finrank_lt hdim f U K
      hU hK hKU hf] with L hL x
    by_contra hx
    obtain ⟨i, hi⟩ := hcov L ⟨x, hx⟩
    exact hL i hi
