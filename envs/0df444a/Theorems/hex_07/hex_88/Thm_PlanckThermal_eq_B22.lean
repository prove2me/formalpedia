-- Prove2me | Theorems.hex_07.hex_88.Thm_PlanckThermal_eq_B22
-- name    : PlanckThermal.eq_B22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:55.681374+00:00
-- url     : https://prove2.me/theorems/078862ba-af0f-58cf-aa16-41c7a9f983c7
-- title:
--   Eq. (B.22) — QFI bound for $k$-separable evolutions (corrected: constant $(t^2/\hbar^2)k^2\lceil n/k\rceil\|h\|^2$, no factor $1/4$)
-- statement:
--   Let $S+M$ consist of $n$ finite-dimensional sites of $S$ and $m$ finite-dimensional factors of $M$. Let $H_\theta(t)=H_0(t)+\theta\sum_{i=1}^nh_i$ with $H_0$ continuous and Hermitian and each $h_i$ Hermitian, acting on site $i$ of $S$ only (B.18), all with the same spectral seminorm $\|h_i\|=\|h\|$. Let $U_\theta(t)$ be the propagator of $H_\theta$, $\rho(0)$ a density matrix, $\rho_\theta(t)=U_\theta(t)\rho(0)U_\theta(t)^\dagger$, $k\ge1$ and $t\ge0$. If $\rho_{\theta_0}(t')$ is $k$-separable (B.19) for every $t'\in[0,t]$, then
--
--   $$
--   F\big(\rho_\theta(t)\big)\Big|_{\theta_0}\le\frac{t^2}{\hbar^2}\,k^2\Big\lceil\frac nk\Big\rceil\,\|h\|^2.
--   $$
--
--   Without entanglement ($k=1$) the QFI grows at most linearly in the number of sites; the quadratic (Heisenberg) scaling requires $k$ of order $n$.
--
--   Differences from the source:
--   - correction: $F_\theta(\rho_\theta)\le\frac{t^2}{\hbar^2}k^2\lceil n/k\rceil\frac{\|h\|^2}{4}$ → $F\le\frac{t^2}{\hbar^2}k^2\lceil n/k\rceil\|h\|^2$; reason: the printed bound is false: for $n=k=1$, $H_0=0$, trivial $M$ and $\rho(0)=|+\rangle\langle+|$ in the extremal eigenvectors of $h$, the state is trivially 1-separable and its QFI is $t^2\|h\|^2/\hbar^2$ (the equality case of (B.6), (F.5)), four times the printed bound. In the normalization (A.13) the pure-state QFI is $4\,\mathrm{Var}$; (B.17) drops this 4 while still claiming to yield (B.7), and (B.21) inherits it
--   - reading: "$\rho_\theta$ in (B.16) is $k$-separable" → $\rho_{\theta_0}(t')$ $k$-separable for every $t'\in[0,t]$; reason: (B.16) evaluates $\rho_\theta(st)$ for all $s\in[0,1]$ at the parameter value where the QFI is taken
--   - encoding: $S=\bigotimes_iS_i$, $M$ arbitrary → $M=\bigotimes_{j=1}^m M_j$ with any $m$, factors of any finite dimension; reason: $m=1$ is an arbitrary finite-dimensional $M$; finer factorizations only enlarge the partitions allowed in (B.19)
--   - reading: Hamiltonian $H_\theta(t)$ with no stated regularity in $t$ → $H_0$ continuous; reason: needed for the propagator to exist; excluded: discontinuous time dependence
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: $F(\rho_\theta)=\mathrm{Tr}[\partial_\theta\rho_\theta J^{-1}_{\rho_\theta}[\partial_\theta\rho_\theta]]$ (A.13) → $\sum_{ij}2|(\partial_\theta\rho_\theta)_{ij}|^2/(p_i+p_j)$ in an eigenbasis, terms with $p_i+p_j=0$ omitted, entrywise derivative; reason: this is (A.12)–(A.13) with $J^{-1}_\rho$ acting on the support of $\rho$
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (B.22), p. SM 4 (PDF p. 11)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine
import Definitions.hex_7a.hex_be.Def_PlanckThermal_KSeparable

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (B.22)** (QFI bound for `k`-separable evolutions, p. SM 4; corrected constant). The
total system `S + M` consists of `n` sites of `S` (factors `Sum.inl i`) and `m` factors of `M`
(factors `Sum.inr j`), all finite-dimensional. Let `H_θ(t) = H₀(t) + θ Σᵢ hᵢ` with `H₀` continuous
and Hermitian and `hᵢ` Hermitian acting on site `i` only, all with the same spectral seminorm
`‖hᵢ‖ = c`; `U_θ(t)` its propagator and `ρ_θ(t) = U_θ(t) ρ(0) U_θ(t)†`. If `k ≥ 1` and `ρ_{θ₀}(t')`
is `k`-separable for every `t' ∈ [0, t]`, then
`F(ρ_θ(t))|_{θ₀} ≤ (t²/ℏ²) k² ⌈n/k⌉ c²`
(the printed bound carries an extra factor `1/4`, which is false; see the item's statement). -/
theorem eq_B22 (n m k : ℕ) (hk : 1 ≤ k) (loc : Fin n ⊕ Fin m → Type)
    [∀ x, Fintype (loc x)] [∀ x, DecidableEq (loc x)] (ℏ : ℝ) (hℏ : 0 < ℏ)
    (H₀ : ℝ → Matrix ((x : Fin n ⊕ Fin m) → loc x) ((x : Fin n ⊕ Fin m) → loc x) ℂ)
    (hH₀ : ∀ t, (H₀ t).IsHermitian) (hH₀c : Continuous H₀)
    (h : (i : Fin n) → Matrix (loc (Sum.inl i)) (loc (Sum.inl i)) ℂ)
    (hh : ∀ i, (h i).IsHermitian) (c : ℝ) (hc : ∀ i, specSeminorm (h i) = c)
    (ρ0 : Matrix ((x : Fin n ⊕ Fin m) → loc x) ((x : Fin n ⊕ Fin m) → loc x) ℂ)
    (hρ0 : IsDensity ρ0) (θ₀ t : ℝ) (ht : 0 ≤ t) :
    let Hdot := ∑ i : Fin n, siteOp loc (Sum.inl i) (h i)
    let ρ : ℝ → ℝ → Matrix ((x : Fin n ⊕ Fin m) → loc x) ((x : Fin n ⊕ Fin m) → loc x) ℂ :=
      fun θ s => propagator ℏ (fun r => H₀ r + (θ : ℂ) • Hdot) s * ρ0 *
        (propagator ℏ (fun r => H₀ r + (θ : ℂ) • Hdot) s)ᴴ
    (∀ s ∈ Set.Icc (0 : ℝ) t,
        IsKSeparable loc k (fun x : Fin n ⊕ Fin m => x.isLeft = true) (ρ θ₀ s)) →
      qfi (fun θ => ρ θ t) θ₀ ≤
        t ^ 2 / ℏ ^ 2 * (k : ℝ) ^ 2 * (⌈(n : ℝ) / (k : ℝ)⌉ : ℝ) * c ^ 2 := by sorry

end PlanckThermal
