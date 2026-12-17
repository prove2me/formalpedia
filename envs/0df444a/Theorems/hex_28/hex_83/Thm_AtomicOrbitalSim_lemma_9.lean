-- Prove2me | Theorems.hex_28.hex_83.Thm_AtomicOrbitalSim_lemma_9
-- name    : AtomicOrbitalSim.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:32.168193+00:00
-- url     : https://prove2.me/theorems/288312da-2870-5385-a141-c9e350bbbf93
-- title:
--   Lemma 9: exponential sums $\le2d!(6/(\delta\zeta))^de^{-\zeta r'/2}$ (12) and inverse-distance sums $O(g_d(n))$ (13) for $\delta$-separated points (corrected: $J\ne I$ in (12))
-- statement:
--   Let $d\ge1$, $\delta>0$, and let $r_1,\dots,r_n\in\mathbb R^d$ satisfy $\min_{I\ne J}|r_I-r_J|\ge\delta$. Then
--
--   (12) for all $\zeta>0$, $r'\ge0$ and every $I$:
--   $$\sum_{J\ne I,\ |r_I-r_J|\ge r'}e^{-\zeta|r_I-r_J|}\le2\,d!\Big(\frac{6}{\delta\zeta}\Big)^de^{-\zeta r'/2};$$
--
--   (13) there is $C>0$, depending only on $d$ and $\delta$, such that for every $n\ge1$, every such configuration and every $I$: $\sum_{J\ne I}1/|r_I-r_J|\le C\log n$ if $d=1$ and $\le C\,n^{(d-1)/d}$ if $d>1$.
--
--   Differences from the source:
--   - correction: (12) sums over all J with |r_I − r_J| ≥ r', for all r' ≥ 0 → the sum over J ≠ I with |r_I − r_J| ≥ r'; reason: at r' = 0 the printed sum contains J = I, contributing e⁰ = 1, while the right side can be < 1: n = 1, d = 3, δζ = 100 gives 1 > 2·3!·0.06³ ≈ 0.0026; for r' > 0 the two sums coincide, and the proof's count ((r+δ/2)/(δ/2))^d ≤ (3r/δ)^d needs r ≥ δ, true for J ≠ I; Lemmas 11, 13 and the λ_min bound apply (12) in this form (DISPROOF.md)
--   - generalization: {r_1, …, r_n} ⊂ ℝ³ in a d-dimensional configuration → points r : Fin n → ℝ^d (EuclideanSpace ℝ (Fin d)) for any d ≥ 1; reason: both sums depend only on the distances |r_I − r_J|, and a d-dimensional configuration in ℝ³ is isometric to a point set of ℝ^d
--   - encoding: max_I Σ_{J≠I} 1/|r_I − r_J| = O(log n) / O(n^{(d−1)/d}) → ∃ C > 0 (after d, δ) such that ∀ n ≥ 1, every δ-separated r and every I: Σ_{J≠I} 1/|r_I − r_J| ≤ C · g_d(n); reason: O(·) as n → ∞ uniformly over configurations; the maximum over I is the bound for every I; at n = 1 the sum is empty and g_1(1) = 0
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Lemma 9, p. 9

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

namespace AtomicOrbitalSim

/-- Lemma 9 (arXiv:2610.00950v1, p. 9), corrected in (12): the term `J = I` is excluded.
Let `r_1, …, r_n ∈ ℝ^d` (`d ≥ 1`) satisfy `min_{I ≠ J} |r_I − r_J| ≥ δ > 0`. Then
(12) for all `ζ > 0`, `r' ≥ 0` and every `I`,
`Σ_{J ≠ I, |r_I − r_J| ≥ r'} e^{−ζ|r_I − r_J|} ≤ 2 d! (6/(δζ))^d e^{−ζr'/2}`; and
(13) there is a constant `C > 0` depending only on `d` and `δ` such that for every `n ≥ 1`, every such
configuration and every `I`, `Σ_{J ≠ I} 1/|r_I − r_J| ≤ C log n` if `d = 1` and
`≤ C n^{(d−1)/d}` if `d > 1`. -/
theorem lemma_9 (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    (∀ (n : ℕ) (r : Fin n → EuclideanSpace ℝ (Fin d)), IsSeparated r δ →
      ∀ ζ : ℝ, 0 < ζ → ∀ r' : ℝ, 0 ≤ r' → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖),
            Real.exp (-ζ * ‖r I - r J‖) ≤
          2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → EuclideanSpace ℝ (Fin d),
      IsSeparated r δ → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C * gd d n) := by sorry

end AtomicOrbitalSim
