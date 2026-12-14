-- Prove2me | Theorems.hex_30.hex_8c.Thm_SymBreakQGT_lemma_J_12
-- name    : SymBreakQGT.lemma_J_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:38.593009+00:00
-- url     : https://prove2.me/theorems/308c4dbb-e462-5ce7-a976-8aa9eb7838d9
-- title:
--   Lemma J.12 — irreducible su(2) representations: ONB |j,m⟩ with the standard ladder action; dim W = 2j+1, ‖J₊‖ = ‖J₋‖ ≤ j + 1/2
-- statement:
--   **Lemma J.12** (irreducible su(2) representations; arXiv:2609.11926v3, SM p. 61). Let `W ≠ {0}` be a
--   finite-dimensional complex inner-product space and `J₊, J₋, J₃` operators with `[J₃, J±] = ±J±`,
--   `[J₊, J₋] = 2J₃`, `J₊† = J₋`, `J₃† = J₃` (J.40), `W` irreducible. Then there are `j ∈ ½ℤ_{≥0}` and an
--   orthonormal basis `{|j, m⟩ : m = −j, …, j}` (J.41) with `J₃|j, m⟩ = m|j, m⟩`,
--   `J±|j, m⟩ = √((j ∓ m)(j ± m + 1)) |j, m ± 1⟩` (J.42); consequently `dim W = 2j + 1` and
--   `‖J₊‖ = ‖J₋‖ ≤ j + ½` (J.43). Here `j = k/2` and `|j, m⟩ = b i` with `m = −j + i`, `i = 0, …, k`.
--
--   Differences from the source:
--   - encoding: j ∈ ½ℤ≥0, |j, m⟩, m = −j, …, j → j = k/2, |j, m⟩ = b i with m = −j + i, i ∈ Fin (k+1); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.12, SM p. 61 (PDF 71)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.12** (irreducible su(2) representations; arXiv:2609.11926v3, SM p. 61). Let `W ≠ {0}` be a
finite-dimensional complex inner-product space and `J₊, J₋, J₃` operators with `[J₃, J±] = ±J±`,
`[J₊, J₋] = 2J₃`, `J₊† = J₋`, `J₃† = J₃` (J.40), `W` irreducible. Then there are `j ∈ ½ℤ_{≥0}` and an
orthonormal basis `{|j, m⟩ : m = −j, …, j}` (J.41) with `J₃|j, m⟩ = m|j, m⟩`,
`J±|j, m⟩ = √((j ∓ m)(j ± m + 1)) |j, m ± 1⟩` (J.42); consequently `dim W = 2j + 1` and
`‖J₊‖ = ‖J₋‖ ≤ j + ½` (J.43). Here `j = k/2` and `|j, m⟩ = b i` with `m = −j + i`, `i = 0, …, k`. -/
theorem lemma_J_12 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (Jp Jm J3 : W →ₗ[ℂ] W)
    (h3p : J3 * Jp - Jp * J3 = Jp) (h3m : J3 * Jm - Jm * J3 = -Jm)
    (hpm : Jp * Jm - Jm * Jp = (2 : ℂ) • J3)
    (hadj : LinearMap.adjoint Jp = Jm) (h3adj : LinearMap.adjoint J3 = J3)
    (hirr : ∀ S : Submodule ℂ W, (∀ v ∈ S, Jp v ∈ S) → (∀ v ∈ S, Jm v ∈ S) →
      (∀ v ∈ S, J3 v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ (k : ℕ) (b : OrthonormalBasis (Fin (k + 1)) ℂ W),
      let j : ℝ := k / 2
      let mval : Fin (k + 1) → ℝ := fun i => -j + i
      (∀ i, J3 (b i) = (mval i : ℂ) • b i) ∧
      (∀ i : Fin (k + 1), Jp (b i) =
        if h : (i : ℕ) + 1 < k + 1 then
          (Real.sqrt ((j - mval i) * (j + mval i + 1)) : ℂ) • b ⟨i + 1, h⟩ else 0) ∧
      (∀ i : Fin (k + 1), Jm (b i) =
        if h : 1 ≤ (i : ℕ) then
          (Real.sqrt ((j + mval i) * (j - mval i + 1)) : ℂ) • b ⟨i - 1, by omega⟩ else 0) ∧
      Module.finrank ℂ W = k + 1 ∧
      ‖LinearMap.toContinuousLinearMap Jp‖ = ‖LinearMap.toContinuousLinearMap Jm‖ ∧
      ‖LinearMap.toContinuousLinearMap Jp‖ ≤ j + 1 / 2 := by sorry

end SymBreakQGT
