-- Prove2me | Theorems.hex_1c.hex_cf.Thm_UntelegraphableEnc_proposition_16
-- name    : UntelegraphableEnc.proposition_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:28.552501+00:00
-- url     : https://prove2.me/theorems/1ccf1300-68fe-518f-9523-dbe9b9483fbd
-- title:
--   Proposition 16 — the computational-basis telegraphing-distinguishing attack on Q_{r,n}: 1/2 + C(2r,r)/2^{2r+1} = 1/2 + 1/(2√(πr)) + O(1/r^{3/2})
-- statement:
--   **Proposition 16.** The telegraphing-distinguishing probability of the attack $\mathcal A$ of §6.4 is
--   $$c^2_{1\to1}(\mathcal Q_{r,n}|\mathcal A)=\frac12+\frac1{2^{2r+1}}\binom{2r}r=\frac12+\frac1{2\sqrt{\pi r}}+O\Big(\frac1{r^{3/2}}\Big).$$
--   Here $m_0\ne m_1\in[n]$ are arbitrary, $\Phi$ is the computational-basis measurement of $\mathbb C^{rn}$, $P^U_{m_0}=\sum_{i\in G_{0,U}}|i\rangle\langle i|$ and $P^U_{m_1}=\sum_{i\notin G_{0,U}}|i\rangle\langle i|$ with $G_{0,U}=\{i:\langle i|U\sigma_{m_0}U^*|i\rangle\ge\langle i|U\sigma_{m_1}U^*|i\rangle\}$. Both clauses: (a) for all $r\ge1$ and distinct $m_0,m_1$, $\mathcal A$ is a 1-to-1 2-message cloning attack over $\mathcal M$ with the exact value; (b) there is one constant $C$ with $\big|c^2_{1\to1}(\mathcal Q_{r,n}|\mathcal A)-\frac12-\frac1{2\sqrt{\pi r}}\big|\le\frac C{r^{3/2}}$ for all $r\ge1$, $n$, $m_0\ne m_1$.
--
--   Differences from the source:
--   - reading: $G_{1,U}=[2r]\setminus G_{0,U}$ → $G_{1,U}=[rn]\setminus G_{0,U}$; reason: the computational basis of $\mathbb C^{rn}$ is indexed by $[rn]$; $[2r]$ is carried over from §6.1, where $rn=2r$
--   - reading: $O(\cdot)$ / $\Omega(\cdot)$ (never defined in the paper) → one existential constant, quantified before all parameters (uniform in them); an $O(\cdot)$ inside a lower bound is an error term bounded below by $-C$ times its argument; reason: the only reading under which a bound with an error term is non-vacuous and uniform, as the proofs (explicit Stirling bounds) give
--   - encoding: "the attack $\mathcal A$ above" → an explicit conjunct that $\mathcal A$ is a valid 1-to-1 2-message cloning attack over $\mathcal M$; reason: the paper introduces $\mathcal A$ as a telegraphing-distinguishing attack
--   - encoding: $r,n\in\mathbb N$ → $r\ge1$; reason: $\sigma_i=\frac1r\sum_j|j\rangle\langle j|$ is undefined at $r=0$; only an undefined case is excluded
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Proposition 16, p. 30

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Proposition 16** (arXiv:2510.00903v1, Proposition 16, p. 30). The telegraphing-distinguishing
probability of the attack `A` above is
`c²_{1→1}(Q_{r,n}|A) = 1/2 + (1/2^{2r+1}) C(2r, r) = 1/2 + 1/(2√(πr)) + O(1/r^{3/2})`.

`A` is the telegraphing-distinguishing attack of §6.4 for distinct `m_0, m_1 ∈ [n]`
(computational-basis measurement, guess `0` iff `⟨i|Uσ_{m_0}U*|i⟩ ≥ ⟨i|Uσ_{m_1}U*|i⟩`). First clause:
it is a 1-to-1 2-message cloning attack over `ℳ` with the exact value; second clause: one constant
`C`, uniform in `r ≥ 1`, `n` and `m_0 ≠ m_1`. -/
theorem proposition_16 :
    (∀ (r n : ℕ) (m₀ m₁ : Fin n), 1 ≤ r → m₀ ≠ m₁ →
      IsCloningAttack 2 measChannels (pairwiseAttack r n m₀ m₁) ∧
        cloningProb (pairwiseAttack r n m₀ m₁) =
          1 / 2 + ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1)) ∧
    (∃ C : ℝ, ∀ (r n : ℕ) (m₀ m₁ : Fin n), 1 ≤ r → m₀ ≠ m₁ →
      |cloningProb (pairwiseAttack r n m₀ m₁) - 1 / 2 - 1 / (2 * Real.sqrt (Real.pi * r))| ≤
        C / (r : ℝ) ^ (3 / 2 : ℝ)) := by sorry

end UntelegraphableEnc
