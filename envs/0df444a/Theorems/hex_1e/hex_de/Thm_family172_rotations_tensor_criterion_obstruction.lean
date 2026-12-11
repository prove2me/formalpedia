-- Prove2me | Theorems.hex_1e.hex_de.Thm_family172_rotations_tensor_criterion_obstruction
-- name    : family172_rotations_tensor_criterion_obstruction
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T10:44:10.687792+00:00
-- url     : https://prove2.me/theorems/1edee90c-345d-5be3-b61e-e48c742859b9
-- title:
--   Tensor criterion obstruction for three rotations of a centered isotropic planar base
-- statement:
--   Let K be a field of characteristic zero with a ℚ-linear derivation δ. Let a finite labeled planar base consist of δ-constant points with zero centroid and second moment c times the identity, with c nonzero. Let u²+v²=1, δu=−v and δv=u. Take the identity and the two opposite rotations of the base. For the augmented points p of these three copies, no 3 by 3 matrix with entries in K ⊗ℚ K can have every tensor evaluation (p⊗1)ᵀ P (1⊗p) equal to zero and have both spatial diagonal entries multiply to one. The proof uses weights (−2,1,1). The triangle specialization is in the source packet. The result is algebraic over the specified differential field. Alexander Richard Towell, with substantial OpenAI Codex assistance. OpenAI supplied the square construction and derivation mechanism. Pico, operated by Håkon Åmdal, independently checked the earlier calculations. See https://github.com/piiiico/openai-math-counterexamples/pull/28.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/0a623baf352c4d38c46e6380d0ffbf5f1daf2ac7/rows/172/rotation_moments/lean

import Mathlib
open scoped BigOperators TensorProduct

theorem family172_rotations_tensor_criterion_obstruction {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (δ : Derivation ℚ K K) (x y : ι → K) (c u v : K)
    (hx0 : ∑ j, x j = 0) (hy0 : ∑ j, y j = 0)
    (hxx : ∑ j, x j * x j = c) (hyy : ∑ j, y j * y j = c)
    (hxy : ∑ j, x j * y j = 0) (hc : c ≠ 0)
    (circle : u ^ 2 + v ^ 2 = 1)
    (hx : ∀ j, δ (x j) = 0) (hy : ∀ j, δ (y j) = 0) (hu : δ u = -v) (hv : δ v = u) :
    let p : Fin 3 → ι → Fin 3 → K := fun r j =>
      ![![1, x j, y j], ![1, u * x j - v * y j, v * x j + u * y j],
        ![1, u * x j + v * y j, -v * x j + u * y j]] r
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K),
      (∀ r j, (∑ i : Fin 3, ∑ k : Fin 3,
        (p r j i ⊗ₜ[ℚ] (1 : K)) * P i k * ((1 : K) ⊗ₜ[ℚ] p r j k)) = 0) ∧
      LinearMap.mul' ℚ K (P 1 1) = 1 ∧ LinearMap.mul' ℚ K (P 2 2) = 1 := by sorry
