-- Prove2me | Theorems.hex_40.hex_8c.Thm_OneGateComplexity_lemma_10
-- name    : OneGateComplexity.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.89172+00:00
-- url     : https://prove2.me/theorems/408c6510-0e08-5e64-a421-96c38034077c
-- title:
--   Lemma 10 (corrected: prefactor C) — uniform moment gap ⇒ small-ball bound (A.1) and complexity growth (A.2)
-- statement:
--   There exist absolute constants $a,c,C>0$ such that the following holds. For every $n$, let $\nu$ be a Borel probability measure on $U(N)$ (the one-step law of a random walk, $U_T=G_T\cdots G_1$ with $G_i$ i.i.d. $\nu$), and suppose the walk has spectral gap $0<\gamma\le1$ uniformly for all $k$-th moments: $\|\mathbb E_\nu[\rho_k(G)]-\mathbb E_{\mathrm{Haar}}[\rho_k(U)]\|_{\mathrm{op}}\le1-\gamma$ for all $k\ge1$. For every integer $T\ge1$ put $L_T=\min\{\gamma T,D\}$. Then
--   $$\sup_{V\in U(N)}\mathbb P[d_2(U_T,V)\le1]\le C\exp(-aL_T),\qquad(A.1)$$
--   $$\mathbb P\Big[C_{1/2}(U_T)\le\frac{cL_T}{\log n+\log(1+L_T)}\Big]\le C\exp(-aL_T).\qquad(A.2)$$
--
--   Differences from the source:
--   - correction: (A.1), (A.2) with right-hand side exp(−Ω(L_T)) for every T ≥ 1 → right-hand side C·exp(−a·L_T) with an absolute prefactor C > 0; reason: the literal form is false for small L_T: for ν the normalized Haar measure restricted to an operator-norm ball of radius ≤ 1/2 around I, ν has a uniform k-moment gap γ > 0 (its density makes ‖E_ν π‖ < 1 on every nontrivial irreducible representation of PU(N), tending to 0 with dim π), yet at T = 1 both probabilities equal 1 > exp(−aγ); the proof takes k = αL_T, which needs L_T ≥ 1/α (p. 22), and gives the bound with a prefactor (k = max(1, ⌊αL_T⌋))
--   - reading: exp(−Ω(L_T)) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - reading: 'a random walk' on U(N) → U_T = G_T ⋯ G_1 with G_i i.i.d. of a Borel probability law ν on U(N); reason: the proof's M_k = E[ρ_k(G)] over the one-step walk and M_k^T for T steps (p. 22)
--   - encoding: E_ν[ρ_k(G)], E_Haar[ρ_k(U)] → entrywise integrals (momentOp) against ν and the normalized Haar measure haarU; reason: the integrands are bounded continuous functions; same operators
--   - encoding: sup_V P[…] ≤ X → ∀ V, P[…] ≤ X; reason: a supremum is bounded by X iff every term is
--   - encoding: C_ε(U) ≤ x → (complexity ε U : ℝ≥0∞) ≤ ENNReal.ofReal x with complexity ε U ∈ ℕ∞ the least r such that some product of r two-qubit gates is within operator norm ε (⊤ if none); reason: the least number of gates is attained; for x ≥ 0 the events coincide
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
--   - encoding: n ≥ 1 implicit (log n in (A.2)) → every n : ℕ, with Real.log 0 = 0 at n = 0; reason: at n = 0 (N = 1, D = 0) L_T = 0 and both right-hand sides equal C, so the claim holds for any C ≥ 1; for n ≥ 1 log n is the source value; no instance of the source is changed
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 10, p. 22

import Mathlib
import Definitions.hex_9c.hex_d4.Def_OneGateComplexity_MomentGap

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 10 (arXiv:2609.17457v1, p. 22), corrected with a prefactor `C`. There exist absolute
constants `a, c, C > 0` such that: for every `n`, every Borel probability measure `ν` on `U(N)`
(the one-step law of a random walk) with spectral gap `0 < γ ≤ 1` uniformly for all `k`-th
moments, and every integer `T ≥ 1`, with `L_T = min{γT, D}`,
(A.1) `sup_{V ∈ U(N)} P[d₂(U_T, V) ≤ 1] ≤ C exp(−a L_T)`, and
(A.2) `P[C_{1/2}(U_T) ≤ c L_T/(log n + log(1 + L_T))] ≤ C exp(−a L_T)`. -/
theorem lemma_10 :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (ν : Measure (UN n)), IsProbabilityMeasure ν → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        HasUniformMomentGap ν γ → ∀ T : ℕ, 1 ≤ T →
          (∀ V : UN n,
            (walkLaw ν T).real {ω | d2 (walkU ω) (V : Mat n) ≤ 1} ≤
              C * Real.exp (-(a * min (γ * T) (Ddim n : ℝ)))) ∧
          (walkLaw ν T).real
              {ω | (complexity (1 / 2) (walkU ω) : ℝ≥0∞) ≤
                ENNReal.ofReal (c * min (γ * T) (Ddim n : ℝ) /
                  (Real.log n + Real.log (1 + min (γ * T) (Ddim n : ℝ))))} ≤
            C * Real.exp (-(a * min (γ * T) (Ddim n : ℝ))) := by sorry

end OneGateComplexity
