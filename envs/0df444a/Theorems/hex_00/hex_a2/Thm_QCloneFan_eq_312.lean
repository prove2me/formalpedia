-- Prove2me | Theorems.hex_00.hex_a2.Thm_QCloneFan_eq_312
-- name    : QCloneFan.eq_312
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:56.190243+00:00
-- url     : https://prove2.me/theorems/00a2d730-a8a1-54bd-a3ef-3f0769f12431
-- title:
--   Eqs. (307)-(313) — the 1 → 2 Gaussian duplicator meets requirements 1-3 and is amplifier + beam splitter
-- statement:
--   Modes `0, 1` (input and blank) and ancilla `z` (index `2`). The `1 → 2` transformation (312) `x″₀ = x₀ + x₁/√2 + x_z/√2`, `p″₀ = p₀ + p₁/√2 − p_z/√2`, `x″₁ = x₀ − x₁/√2 + x_z/√2`, `p″₁ = p₀ − p₁/√2 − p_z/√2`, `x′_z = x₀ + √2 x_z`, `p′_z = −p₀ + √2 p_z` satisfies requirement 3 (311, canonical commutation relations), requirement 1 (308: on `|α⟩|0⟩|0⟩_z` both output means are those of `|α⟩`) and requirement 2 (310 with `N = 1, M = 2`: every rotated quadrature `c x″_k + d p″_k`, `c² + d² = 1`, of each clone has variance `(1 + 2/1 − 2/2)·½ = 1`); and it is (313) the gain-2 amplifier `a′₀ = √2 a₀ + a_z†`, `a′_z = a₀† + √2 a_z` followed by the 50:50 beam splitter `a″₀ = (a′₀ + a₁)/√2`, `a″₁ = (a′₀ − a₁)/√2`.
--
--   Differences from the source:
--   - encoding: Heisenberg-picture canonical transformation (307) → a real matrix S on the quadratures; requirements 1-3 as means S μ, variances ½ Σ_q (c S_{k0,q} + d S_{k1,q})² on coherent/vacuum input, and S Ω Sᵀ = Ω; reason: the moments of linear combinations of quadratures in a product of coherent states and vacua (covariance I/2)
--   - reading: v = c x + d p with complex c, d, |c|² + |d|² = 1 → real c, d with c² + d² = 1; reason: v is a quadrature (Hermitian) only for real c, d up to a common phase
--   - encoding: ladder-operator form (313) → ladderToQuad u v for a′ = u a + v a†; reason: x′ = Σ Re(u+v)x − Im(u−v)p, p′ = Σ Im(u+v)x + Re(u−v)p
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VIII.C, Eqs. (312)-(314), p. 69

import Mathlib
import Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VIII.C, Eqs. (307)-(313)** (arXiv:1301.2956v4, p. 69; Braunstein et al.). Modes `0, 1`
(input and blank) and ancilla `z` (index `2`). The `1 → 2` transformation (312)
`x″₀ = x₀ + x₁/√2 + x_z/√2`, `p″₀ = p₀ + p₁/√2 − p_z/√2`, `x″₁ = x₀ − x₁/√2 + x_z/√2`,
`p″₁ = p₀ − p₁/√2 − p_z/√2`, `x′_z = x₀ + √2 x_z`, `p′_z = −p₀ + √2 p_z` satisfies requirement 3
(311, canonical commutation relations), requirement 1 (308: on `|α⟩|0⟩|0⟩_z` both output means are
those of `|α⟩`) and requirement 2 (310 with `N = 1, M = 2`: every rotated quadrature `c x″_k + d p″_k`,
`c² + d² = 1`, of each clone has variance `(1 + 2/1 − 2/2)·½ = 1`); and it is (313) the gain-2
amplifier `a′₀ = √2 a₀ + a_z†`, `a′_z = a₀† + √2 a_z` followed by the 50:50 beam splitter
`a″₀ = (a′₀ + a₁)/√2`, `a″₁ = (a′₀ − a₁)/√2`. -/
theorem eq_312 :
    let r : ℝ := (Real.sqrt 2)⁻¹
    let cx : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; 1, -r, r; 1, 0, Real.sqrt 2]
    let cp : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, -r; 1, -r, -r; -1, 0, Real.sqrt 2]
    let S : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun p q =>
      if p.2 = 0 ∧ q.2 = 0 then cx p.1 q.1 else if p.2 = 1 ∧ q.2 = 1 then cp p.1 q.1 else 0
    let uAmp : Matrix (Fin 3) (Fin 3) ℂ := !![(Real.sqrt 2 : ℂ), 0, 0; 0, 1, 0; 0, 0, (Real.sqrt 2 : ℂ)]
    let vAmp : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    let uBS : Matrix (Fin 3) (Fin 3) ℂ := !![(r : ℂ), (r : ℂ), 0; (r : ℂ), -(r : ℂ), 0; 0, 0, 1]
    PreservesCCR S ∧
    S = ladderToQuad uBS 0 * ladderToQuad uAmp vAmp ∧
    (∀ x p : ℝ, let μ : Fin 3 × Fin 2 → ℝ := fun q => if q.1 = 0 then (if q.2 = 0 then x else p) else 0
      ∀ k : Fin 3, k ≠ 2 → (S *ᵥ μ) (k, 0) = x ∧ (S *ᵥ μ) (k, 1) = p) ∧
    ∀ k : Fin 3, k ≠ 2 → ∀ c d : ℝ, c ^ 2 + d ^ 2 = 1 →
      quadVariance S k c d = (1 + 2 / 1 - 2 / 2) * (1 / 2 : ℝ) := by sorry

end QCloneFan
