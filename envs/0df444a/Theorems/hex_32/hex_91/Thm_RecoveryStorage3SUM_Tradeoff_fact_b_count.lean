-- Prove2me | Theorems.hex_32.hex_91.Thm_RecoveryStorage3SUM_Tradeoff_fact_b_count
-- name    : RecoveryStorage3SUM.Tradeoff.fact_b_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:49:06.006793+00:00
-- url     : https://prove2.me/theorems/329115c4-daa3-5991-b696-d2c5bf865bf5
-- title:
--   Fact (b), Lemma 4.3: $\sum_q|\{i: u_i\ne v_i,\,u_i\equiv_q v_i\}|\le|T|\log D/\log P$
-- statement:
--   Fact (b) of Lemma 4.3 in counting form: expected number of prime collisions, Section 4.1, p.11 (also used in Lemmas 4.4 and 4.6).
--
--   Let $T$ be a finite index set and $u,v:T\to\mathbb Z$ with $|u_i-v_i|\le D$ for all $i\in T$, where $D\ge1$. Let $\mathcal P$ be a finite set of primes, all at least $P\ge2$. Then
--
--   $$\sum_{q\in\mathcal P}\bigl|\{i\in T:\ u_i\ne v_i,\ u_i\equiv v_i\ (\mathrm{mod}\ q)\}\bigr|\le|T|\cdot\frac{\log D}{\log P}.$$
--
--   Dividing by $|\mathcal P|$, the expected number of indices with $u_i\ne v_i$ but $u_i\equiv_q v_i$, for $q$ uniform on $\mathcal P$, is at most $|T|\log D/(|\mathcal P|\log P)$. This is fact (b) of Lemma 4.3 summed over a family of pairs: two distinct integers are congruent modulo the random prime with probability $O(1/(n^{2-\delta}\log^2 n))$ when $\mathcal P$ is the set of primes of $[R,2R)$ with $R=n^{2-\delta}\log^3 n$. It gives cases 3 and 4 of Lemma 4.3, the union bound of Lemma 4.4, and the expectation in Lemma 4.6 in one statement.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, fact (b) ('If a+b != a'+b' then the probability both are congruent mod p is O(1/(n^{2-delta} log^2 n)) (Lemma 2.2)'), p.11; Lemma 2.2, p.5

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Fact (b) in the proof of Lemma 4.3 (and Lemmas 4.4, 4.6), counting form, pp.11–12: for any finite
family `T` of pairs of integers `(u_i, v_i)` with `|u_i - v_i| ≤ D` (`D ≥ 1`) and any set `Pr` of
primes all `≥ P ≥ 2`, `∑_{q ∈ Pr} |{i ∈ T : u_i ≠ v_i, u_i ≡ v_i (mod q)}| ≤ |T| · log D / log P`;
dividing by `|Pr|` bounds the expected number of collisions under a uniformly random prime. -/
theorem fact_b_count {ι : Type} (T : Finset ι) (u v : ι → ℤ) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ i ∈ T, ((u i - v i).natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    (∑ q ∈ Pr, ((T.filter (fun i => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ)) ≤
      (T.card : ℝ) * (Real.log D / Real.log P) := by sorry

end RecoveryStorage3SUM.Tradeoff
