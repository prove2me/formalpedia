-- Prove2me | Theorems.hex_1f.hex_3b.Thm_SmithSmolinAddExt_lemma_11
-- name    : SmithSmolinAddExt.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:06.195212+00:00
-- url     : https://prove2.me/theorems/1f3bf405-b33d-5fed-ad4f-ebef74d9679b
-- title:
--   Lemma 11: $Q^{(1)}(\mathcal T^{BB84}_q)=H(\frac12-2q(1-q))-H(2q(1-q))$ (corrected: $4q(1-q)\le1/2$)
-- statement:
--   For every $q\in[0,1]$ with $4q(1-q)\le1/2$,
--   $$Q^{(1)}\big(\mathcal T^{BB84}_q\big)=H\big(\tfrac12-2q(1-q)\big)-H\big(2q(1-q)\big),$$
--   where $\mathcal T^{BB84}_q(\rho)=\frac12\mathcal N^{ad}_{\gamma(q)}(\rho)\otimes|0\rangle\langle0|+\frac12Y\mathcal N^{ad}_{\gamma(q)}(Y\rho Y)Y\otimes|1\rangle\langle1|$, $\gamma(q)=4q(1-q)$.
--
--   Differences from the source:
--   - correction: no range for q → q ∈ [0, 1] with 4q(1 − q) ≤ 1/2; reason: T^BB84_q is degradable only for γ(q) = 4q(1 − q) ≤ 1/2 (PDF p. 5: N^ad_γ 'is degradable as long as γ ≤ 1/2'); for γ ∈ (1/2, 1] the right side H((1 − γ)/2) − H(γ/2) is negative while the left side is ≥ 0 (counterexample q = 1/2: right side H(0) − H(1/2) = −1); q ∈ [0, 1] because q is an error probability
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 11, PDF p. 5

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_8b.hex_97.Def_SmithSmolinAddExt_FlaggedExtensions
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 11, PDF p. 5.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Lemma 11** (arXiv:0712.2471v1, PDF p. 5, Eq. (45), domain corrected):
"`Q^(1)(T^BB84_q) = H(½ − 2q(1 − q)) − H(2q(1 − q))`". For `q ∈ [0, 1]` with `4q(1 − q) ≤ 1/2`,
where `T^BB84_q` is degradable; for `4q(1 − q) > 1/2` the right side is negative while
`Q^(1) ≥ 0` (at `q = 1/2` it is `H(0) − H(1/2) = −1`). -/
theorem lemma_11 (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hγ : 4 * q * (1 - q) ≤ 1 / 2) :
    Q1 (TBB84 q hq) =
      WildeQIT.binaryEntropy (1 / 2 - 2 * q * (1 - q)) -
        WildeQIT.binaryEntropy (2 * q * (1 - q)) := by sorry

end SmithSmolinAddExt
