-- Prove2me | Theorems.hex_1a.hex_5e.Thm_RecoveryStorage3SUM_Tradeoff_loads_sq_lower
-- name    : RecoveryStorage3SUM.Tradeoff.loads_sq_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:52:52.585128+00:00
-- url     : https://prove2.me/theorems/1a5e3c83-94a6-5796-81ce-e3b778f002df
-- title:
--   Lemma 4.3, lower bound: $|U|^2\le Lp\sum_{i,r}d_{i,r}^2$
-- statement:
--   A lower bound on the loads, complementing Lemma 4.3 (p.11).
--
--   Let $U$ be a finite set of integer pairs (in the paper, the unmarked pairs of $A\times B$). Let $\pi$ assign to each integer $a$ a part $\pi(a)\in[L]$, let $p\ge1$, and let the loads be
--   $$d_{i,r}=\bigl|\{(a,b)\in U:\ \pi(a)=i,\ (a+b)\bmod p=r\}\bigr|\qquad(i\in[L],\ r\in[p]).$$
--   Then
--
--   $$|U|^2\ \le\ L\,p\,\sum_{i\in[L]}\sum_{r\in[p]}d_{i,r}^2 .$$
--
--   Lemma 4.3 bounds the expected sum of squared loads above by $2n^2$, and the load check accepts runs with $\sum_{i,r}d_{i,r}^2\le2n^2\log^2n$. Since $Lp=\tilde\Theta(n^2)$, this statement shows that, whenever a constant fraction of the $n^2$ pairs is unmarked, every prime and every partition give $\sum_{i,r}d_{i,r}^2=\tilde\Omega(n^2)$. So both the expectation bound of Lemma 4.3 and the threshold of the load check are tight up to polylogarithmic factors.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.3 ('For each partition, E[sum_{i,r} d_{i,r}^2] <= 2n^2'), p.11, and the load check of Section 3.1, p.7; matching lower bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower-bound counterpart of Lemma 4.3, p.11: with `U` the unmarked pairs, `π a ∈ [L]` the part
of `a` and `d_{i,r} = |{(a,b) ∈ U : π a = i, (a + b) mod p = r}|`, every partition and every
modulus `p ≥ 1` satisfy `|U|² ≤ L p ∑_{i,r} d_{i,r}²`. Since `L p = Θ̃(n²)`, when a constant
fraction of the `n²` pairs is unmarked the sum `∑ d_{i,r}²` is `Ω̃(n²)` for every run, so the
bound `E[∑ d_{i,r}²] ≤ 2n²` of Lemma 4.3 (and the load-check threshold) is tight up to
polylogarithmic factors. -/
theorem loads_sq_lower (L p : ℕ) (hp : 0 < p) (U : Finset (ℤ × ℤ)) (π : ℤ → Fin L) :
    ((U.card : ℝ)) ^ 2 ≤ (L * p : ℝ) *
      ∑ i : Fin L, ∑ r ∈ Finset.range p,
        ((U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % (p : ℤ) = r)).card : ℝ) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
