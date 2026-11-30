-- Prove2me | Theorems.hex_19.hex_20.Thm_FullHolant_Supplement_lemma_F_6_11_bounded_projective_orders
-- name    : FullHolant.Supplement.lemma_F_6_11_bounded_projective_orders
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:04.665843+00:00
-- url     : https://prove2.me/theorems/1920d372-7c82-5f11-a1e2-5519834e345c
-- title:
--   Lemma F.6.11 (proof) — projective orders in $\mathrm{PGL}_2(L_0)$ satisfy $\varphi(m)\le 2[L_0:\mathbb Q]$ and are bounded
-- statement:
--   Let $L_0 \subseteq \mathbb C$ be a number field of degree $\delta = [L_0 : \mathbb Q]$. Let $T$ be a nonsingular $2\times 2$ matrix with entries in $L_0$, and suppose its class $[T] \in \mathrm{PGL}_2(L_0)$ has finite projective order $m \ge 1$: the power $T^m$ is a scalar multiple of the identity, and no power $T^k$ with $0 < k < m$ is. Then:
--
--   1. **Totient bound.** Euler's totient satisfies
--   $$\varphi(m) \le 2\delta .$$
--   2. **Bounded orders.** There is a constant $M_0$, depending only on $L_0$, such that every such projective order satisfies $m \le M_0$.
--
--   This is the bounded-torsion step in the termination argument for strict updates. Together with the classification of finite subgroups of $\mathrm{PGL}_2(\mathbb C)$, it bounds the order of every finite transfer group over $L_0$ by $C_0 = \max\{2M_0, 60\}$.
--
--   **Formalization Note.** $L_0$ is an `IntermediateField ℚ ℂ` that is finite-dimensional over $\mathbb Q$, and $\delta$ is `Module.finrank ℚ L₀`. Matrices are indexed by `Fin 2` with complex entries, all lying in $L_0$. Being a scalar is stated with an arbitrary complex scalar, which then automatically lies in $L_0$. The bound produced is $M_0 = ((2\delta+1)!)^{2\delta+1}$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.11 ('Write δ = [L0 : Q]. If [T] ∈ PGL2(L0) has projective order m, the ratio of the two eigenvalues of T is a primitive m-th root of unity ζm. The eigenvalues lie in an extension of L0 of degree at most two, whence φ(m) = [Q(ζm) : Q] ≤ [L0(ζm) : Q] ≤ 2δ. There are therefore only finitely many possible projective element orders. Let M0 be their maximum.'), p.F-35 (PDF p.53).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_11_bounded_projective_orders (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    (∀ (T : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ), (∀ i j, T i j ∈ L) → T.det ≠ 0 → 0 < m →
      (∃ c : ℂ, T ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ k, 0 < k → k < m → ¬ ∃ c : ℂ, T ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      m.totient ≤ 2 * Module.finrank ℚ L) ∧
    ∃ M₀ : ℕ, ∀ (T : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ), (∀ i j, T i j ∈ L) → T.det ≠ 0 → 0 < m →
      (∃ c : ℂ, T ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      (∀ k, 0 < k → k < m → ¬ ∃ c : ℂ, T ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
      m ≤ M₀ := by sorry

end FullHolant.Supplement
