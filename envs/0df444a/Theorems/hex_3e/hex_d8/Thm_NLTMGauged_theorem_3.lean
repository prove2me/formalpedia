-- Prove2me | Theorems.hex_3e.hex_d8.Thm_NLTMGauged_theorem_3
-- name    : NLTMGauged.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:17.332855+00:00
-- url     : https://prove2.me/theorems/3ed8bb0d-059e-5594-92de-921ac9797988
-- title:
--   Theorem 3 — intrinsic magic complexity: linear distance, operator soundness and a growing prime divisor of dim ker H give C^(dmax)_magic > (1/5)log n − (1/5)log log dmax − c_e
-- statement:
--   Consider a family of Hamiltonians $H_n=\sum_{i=1}^{m_n}h_{n,i}$ on $n$ qubits, defined for an unbounded sequence of sizes $n$, with $0\le h_{n,i}\le I$ and uniformly bounded term supports. Let $\mathcal C_n:=\ker H_n$ be their nonzero ground spaces. Suppose there are constants $\Delta_*,\sigma_*>0$, independent of $n$, such that: (i) linear distance, $d(\mathcal C_n)\ge\Delta_*n$; (ii) local testability, $H_n/m_n\ge\sigma_*\Delta_{\mathcal C_n}/n$; (iii) growing prime factor, $\dim\mathcal C_n$ has a prime divisor $p_n$ with $p_n\to\infty$. Let $0\le e<\sigma_*\Delta_*/2$. There is a constant $c_e>0$, independent of $n$ and $d_{\max}$, such that for all sufficiently large $n$: for every integer $2\le d_{\max}<p_n$, every $n$-qubit state $\rho$ with $\mathrm{Tr}(H_n\rho)/m_n\le e$ satisfies
--   $$\mathscr C^{(d_{\max})}_{\rm magic}(\rho)>\tfrac15\log n-\tfrac15\log\log d_{\max}-c_e.$$
--
--   Differences from the source:
--   - encoding: C^(dmax)_magic(ρ) > b, a minimum over preparations of the maximal branch depth → MagicDepthGT dmax ρ b: every preparation of ρ at bound dmax has maximal branch depth > b; reason: min over preparations of max_j depth > b iff every preparation has max_j depth > b; no infimum over a possibly empty set
--   - encoding: a family defined for an unbounded sequence of sizes; 'for all sufficiently large n' → an infinite set S ⊆ ℕ of sizes; ∃ n₀, ∀ n ∈ S, n₀ ≤ n → …; reason: same families and the same eventual quantifier
--   - encoding: (ii) H_n/m_n ≥ σ* Δ_{C_n}/n → H_n − (σ* m_n/n) Δ_{C_n} ⪰ 0; reason: multiplied out by m_n, the form the proof uses (Eq. (18)); avoids dividing by m_n
--   - encoding: d(C) ∈ ℕ (smallest support of a detected operator) → codeDistance C ∈ ℕ∞, ⊤ when no operator is detected; comparisons with reals via ENNReal.ofReal; reason: no instance changes; for dim C = 1 the paper's minimum is over an empty set
--   - reading: log (base not printed) → Real.logb 2 (log₂); reason: the thresholds are derived from 2^{5D/2} and 2^D ≤ c n^{1/5} (Eqs. (21)-(22), (188)-(189)), so log is log₂
--   - encoding: uniformly bounded term supports; p_n → ∞ → ∃ ℓ with every term supported on ≤ ℓ qubits; ∀ B ∃ n₀ ∀ n ∈ S, n ≥ n₀ → p_n ≥ B; reason: the standard meaning
--   - encoding: n-qubit state ρ and Tr(Hρ) → density matrix on (Fin n → Fin 2) and Re Tr(Hρ); reason: Tr(Hρ) is real for Hermitian H and a state ρ
--   - encoding: the closing sentence 'Since p_n → ∞, … ≥ Ω(log n)' → not stated; reason: it is a consequence of the displayed bound, not a further clause
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Theorem 3, p. 5

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
import Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness

open Matrix

namespace NLTMGauged

/-- **Theorem 3** (intrinsic magic complexity, arXiv:2609.40220v1, p. 5). Consider a family of
Hamiltonians `H_n = Σ_{i=1}^{m_n} h_{n,i}` on `n` qubits, defined for an unbounded (infinite) set
`S` of sizes `n`, with `0 ≤ h_{n,i} ≤ I`, uniformly bounded term supports and nonzero ground
spaces `C_n := ker H_n`, and constants `Δ*, σ* > 0` such that (i) `d(C_n) ≥ Δ* n`,
(ii) `H_n/m_n ≥ σ* Δ_{C_n}/n`, (iii) `dim C_n` has a prime divisor `p_n` with `p_n → ∞`
(all bundled in `IntrinsicCriterionHyp`). Let `0 ≤ e < σ*Δ*/2`. There is a constant `c_e > 0`,
independent of `n` and `dmax`, such that for all sufficiently large `n ∈ S`, every integer
`2 ≤ dmax < p_n` and every `n`-qubit state `ρ` with `Tr(H_n ρ)/m_n ≤ e`,
`C^{(dmax)}_magic(ρ) > (1/5) log n − (1/5) log log dmax − c_e` (`log = log₂`). -/
theorem theorem_3 (S : Set ℕ) (m : ℕ → ℕ) (h : (n : ℕ) → Fin (m n) → QOp (Fin n))
    (Δs σs : ℝ) (p : ℕ → ℕ) (hyp : IntrinsicCriterionHyp S m h Δs σs p)
    (e : ℝ) (he0 : 0 ≤ e) (he : e < σs * Δs / 2) :
    ∃ ce : ℝ, 0 < ce ∧ ∃ n₀ : ℕ, ∀ n ∈ S, n₀ ≤ n →
      ∀ dmax : ℕ, 2 ≤ dmax → dmax < p n →
      ∀ ρ : QOp (Fin n), IsDensity ρ → (hamOf (h n) * ρ).trace.re / m n ≤ e →
        MagicDepthGT dmax ρ
          (1 / 5 * Real.logb 2 n - 1 / 5 * Real.logb 2 (Real.logb 2 dmax) - ce) := by sorry

end NLTMGauged
