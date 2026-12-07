-- Prove2me | Theorems.hex_1a.hex_e4.Thm_NeutronDiffQ_theorem_14
-- name    : NeutronDiffQ.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:23.291911+00:00
-- url     : https://prove2.me/theorems/1ae411d2-f560-58cf-8b25-11ef9f43661b
-- title:
--   Theorem 14 — uniform superposition overlap: $||\langle s|\hat v_h\rangle|-\theta|=O(h^{\gamma/(2\pi)})$
-- statement:
--   For the data of Problem 1, assume the weak problem (Problem 2) has a minimum eigenvalue $\lambda_{\min}$, and let $\phi$ be its eigenfunction chosen positive a.e. and normalized by $\|\phi\|_a=1$ (Lemma 28). Let $f=\nu\Sigma_f$ and
--   $$\theta=\frac{\|\sqrt f\,\phi\|_{L^1(\Omega)}}{\|\sqrt f\,\phi\|_{L^2(\Omega)}}\quad\text{(E1)}.$$
--   For an admissible mesh $h=1/n$ let $s=N^{-1/2}\sum_{i}|i\rangle$ be the uniform superposition over the $N=(1/h-1)^3$ mesh nodes, $u_h$ any eigenvector of $(L_h+A_h)^{-1}C_h$ with maximum eigenvalue $k_h$, and $\hat v_h=C_h^{1/2}u_h/\|C_h^{1/2}u_h\|$. Then
--   $$\big||\langle s|\hat v_h\rangle|-\theta\big|=O\big(h^{\gamma/(2\pi)}\big)\quad\text{(E2)},$$
--   with a constant depending on the data, not on $h$ or $u_h$.
--
--   The uniform superposition therefore has asymptotically constant overlap $\theta$ with the principal eigenvector, so it can serve as the initial state of phase estimation.
--
--   **Formalization Note** $h=1/n$. If the region boundaries are such that no mesh is admissible, the statement holds vacuously; the paper assumes admissible meshes exist (Section III.B).
--
--   Differences from the source:
--   - reading: N = (1/h − 1)^d fine mesh nodes → d = 3; reason: Problems 1-5 are posed on [0, 1]³
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 14, p. 48

import Mathlib
import Definitions.hex_06.hex_52.Def_NeutronDiffQ_Overlap

open MeasureTheory
open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 14** (arXiv:2604.05098v2, p. 48). Let `s` be the uniform superposition over the
`N = (1/h − 1)³` mesh nodes, `u_h` an eigenvector of `(L_h + A_h)⁻¹ C_h` with maximum eigenvalue
`k_h`, `v̂_h = C_h^{1/2} u_h / ‖C_h^{1/2} u_h‖`, `f = νΣf`, and
`θ = ‖√f ϕ‖_{L¹(Ω)}/‖√f ϕ‖_{L²(Ω)}` (E1), where `ϕ` is the minimum eigenfunction of Problem 2
(Lemma 28), positive and normalized by `‖ϕ‖_a = 1`. Then `||⟨s|v̂_h⟩| − θ| = O(h^{γ/(2π)})` (E2)
over admissible meshes `h = 1/n`; the constant depends on the data, not on `h` or `u_h`. -/
theorem theorem_14 (data : NeutronData) (lamMin : ℝ)
    (hmin : IsLeast (weakEigenvalues data) lamMin)
    (ϕ : E3 → ℝ) (hϕ : IsWeakEigenpair data lamMin ϕ)
    (hpos : ∀ᵐ x ∂(volume.restrict Omega), 0 < ϕ x) (hnorm : aForm data ϕ ϕ = 1) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      ∀ (u : Node 3 n → ℝ) (k : ℝ), IsTopEigvec data n u k →
        |(|uniformVec n ⬝ᵥ vhat data n u|) - thetaCont data ϕ| ≤
          C * (1 / (n : ℝ)) ^ (data.gamma / (2 * Real.pi)) := by sorry

end NeutronDiffQ
