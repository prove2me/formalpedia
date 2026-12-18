-- Prove2me | Theorems.hex_10.hex_6d.Thm_AtomicOrbitalSim_theorem_2
-- name    : AtomicOrbitalSim.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:34.626115+00:00
-- url     : https://prove2.me/theorems/106d1481-b5ec-5004-b2a2-96d7c47efc1b
-- title:
--   Theorem 2 (Löwdin localization): Löwdin orbitals are orthonormal atomic orbitals with decay parameters $\beta',\zeta'$ independent of $n$ (corrected: gradient bound off all nuclei)
-- statement:
--   Let $L\ge1$ and $\zeta,\beta,\delta,A>0$. There are $\beta',\zeta'>0$, functions of $\zeta,\beta,L,\delta,A$ only, such that for every $n$, all nuclei $r_1,\dots,r_n\in\mathbb R^3$ with $\min_{I\ne J}|r_I-r_J|\ge\delta$, and every atomic-orbital set $\{\chi_{Ii}\}$ for them with $L$ orbitals per nucleus and parameters $\beta,\zeta,A$ (Definition 1), the Löwdin orbitals $\phi_{Ii}=\sum_{J,j}(S^{-1/2})_{Jj,Ii}\chi_{Jj}$ are atomic orbitals with decay parameters $\beta',\zeta'$:
--   - $\phi_{Ii}\in L^2(\mathbb R^3)$;
--   - $\langle\phi_{Ii}|\phi_{Jj}\rangle=\delta_{Ii,Jj}$ (orthonormal: normalized, with Gram matrix $\mathbb 1$ and $\lambda_{\min}=1$);
--   - for every $r\in\mathbb R^3\setminus\{r_1,\dots,r_n\}$, $\phi_{Ii}$ is differentiable at $r$ and $|\nabla\phi_{Ii}(r)|\le\beta'\zeta'e^{-\zeta'|r-r_I|}$.
--
--   Differences from the source:
--   - correction: the Löwdin orbitals satisfy (2), i.e. the gradient bound on ℝ³ \ {r_I} → the gradient bound (with differentiability) on ℝ³ \ {r_1, …, r_n}; reason: ϕ_Ii = Σ_J (S^{−1/2})_{Jj,Ii} χ_Jj involves χ_Jj for every J, which need not be differentiable at r_J: for two normalized Slater 1s orbitals (n = 2, L = 1) S has a nonzero off-diagonal entry, so (S^{−1/2})_{21} ≠ 0 and ϕ_1 inherits the cusp of χ_2 at r_2 (DISPROOF.md); the proof on p. 12 bounds |∇ϕ_Ii| by Σ |(S^{−1/2})_{Ii,Jj}| |∇χ_Jj|, valid exactly where every χ_Jj is differentiable; excluded: the finite set {r_J : J ≠ I}
--   - encoding: 'atomic orbitals with decay parameters β', ζ'' (Definition 1 for the Löwdin set) → L² membership, orthonormality ∫ ϕ_p ϕ_q = δ_pq, and the gradient bound with β', ζ'; reason: orthonormality gives normalization and Gram matrix 𝟙, so λ_min = 1 and (3) holds with any A' ≤ 1
--   - encoding: β', ζ' functions of ζ, β, L, δ, A independent of n → ∃ β' ζ' after (L, ζ, β, δ, A) and before n, the nuclei and the orbital set; reason: the quantifier order is the content of 'independent of n'
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Theorem 2, p. 3

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Theorem 2 (arXiv:2610.00950v1, p. 3), with the gradient bound of the conclusion stated off the
whole nuclear set. Given `L ≥ 1` and `ζ, β, δ, A > 0`, there are `β', ζ' > 0` (functions of
`ζ, β, L, δ, A`, independent of `n`) such that for every `n`, all nuclei `r_1, …, r_n ∈ ℝ³` with
minimal separation `δ`, and every atomic-orbital set `{χ_{Ii}}` for them with parameters `β, ζ, A`
(Definition 1), the Löwdin orbitals `ϕ_{Ii} = Σ_{Jj} (S^{−1/2})_{Jj,Ii} χ_{Jj}` are atomic orbitals with
decay parameters `β', ζ'`: they lie in `L²(ℝ³)`, are orthonormal (`⟨ϕ_{Ii}|ϕ_{Jj}⟩ = δ_{Ii,Jj}`, so
normalized with Gram matrix `𝟙` and `λ_min = 1`), and at every point `r` that is not a nucleus,
`ϕ_{Ii}` is differentiable with `|∇ϕ_{Ii}(r)| ≤ β' ζ' e^{−ζ'|r − r_I|}`. -/
theorem theorem_2 (L : ℕ) (hL : 1 ≤ L) (ζ β δ A : ℝ) (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ)
    (hA : 0 < A) :
    ∃ β' ζ' : ℝ, 0 < β' ∧ 0 < ζ' ∧
      ∀ (n : ℕ) (r : Fin n → E3) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsAtomicOrbitalSet r β ζ A χ →
        (∀ p, MemLp (lowdin χ p) 2) ∧
        (∀ p q, ∫ x, lowdin χ p x * lowdin χ q x = if p = q then 1 else 0) ∧
        (∀ (I : Fin n) (i : Fin L) (x : E3), x ∉ Set.range r →
          DifferentiableAt ℝ (lowdin χ (I, i)) x ∧
            ‖gradient (lowdin χ (I, i)) x‖ ≤ β' * ζ' * Real.exp (-ζ' * ‖x - r I‖)) := by sorry

end AtomicOrbitalSim
