-- Prove2me | Theorems.hex_42.hex_22.Thm_CVShadowTomo_eq_41
-- name    : CVShadowTomo.eq_41
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:46.235499+00:00
-- url     : https://prove2.me/theorems/42224dc1-077b-5629-acfb-347d2e713ba1
-- title:
--   Eq. (41) — for $\lambda\in(0,1]$, $\mathcal N_\lambda$ is the integral of sandwiches by displaced thermal states $\tau_{1/(2\lambda)-1/2}^{\otimes m}$
-- statement:
--   For every number of modes $m$, every $\lambda\in(0,1]$ and every trace-class operator $Z$ on $\mathcal H_m$, the Gaussian white-noise channel (39), $\mathcal N_\lambda(Z)=\int\frac{d^{2m}x}{(2\pi\lambda)^m}e^{-\|x\|^2/(2\lambda)}\mathcal D(x)Z\mathcal D(-x)$, satisfies
--   $$\mathcal N_\lambda(Z)=\int\frac{d^{2m}x}{(2\pi\lambda)^m}\,\mathcal D(x)\tau_\nu^{\otimes m}\mathcal D(x)^\dagger\,Z\,\mathcal D(x)\tau_\nu^{\otimes m}\mathcal D(x)^\dagger,\qquad\nu=\tfrac1{2\lambda}-\tfrac12,$$
--   where $\tau_\nu$ is the single-mode thermal state (42) of mean photon number $\nu$. Both sides are compared through all Fock matrix elements.
--
--   Differences from the source:
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: identities between operators given by integrals (weakly convergent) → equality of every Fock matrix element, the integrals of matrix elements as Bochner integrals; reason: an operator is determined by its matrix elements; the paper's operator integrals converge in the weak sense (p. 6, (24); p. 7, (29))
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Eq. (41), p. 7

import Mathlib
import Definitions.hex_b8.hex_ee.Def_CVShadowTomo_PhaseSpace

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

/-- Eq. (41) (arXiv:2211.07578v2, p. 7; proved in Appendix A, pp. 25-26). For every number of
modes, every `λ ∈ (0, 1]` and every trace-class operator `Z`, the white-noise channel (39) equals
`𝒩_λ(Z) = ∫ d^{2m}x/(2πλ)^m 𝒟(x) τ^{⊗m}_ν 𝒟(x)^† Z 𝒟(x) τ^{⊗m}_ν 𝒟(x)^†` with
`ν = 1/(2λ) − 1/2`, `τ_ν` the single-mode thermal state (42) of mean photon number `ν`.
Both sides are compared entry by entry in the Fock basis (integrals of matrix elements). -/
theorem eq_41 {ι : Type} [Fintype ι] [DecidableEq ι] (lam : ℝ) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (Z : Op ι) (hZ : IsTraceClass Z) (n n' : Occ ι) :
    noiseChan lam Z n n' =
      (((2 * Real.pi * lam) ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
        ∫ x : Phase ι,
          opMul (opMul (opMul (opMul (disp x) (thermal (1 / (2 * lam) - 1 / 2))) (disp x).conjTranspose) Z)
            (opMul (opMul (disp x) (thermal (1 / (2 * lam) - 1 / 2))) (disp x).conjTranspose) n n' := by sorry

end CVShadowTomo
