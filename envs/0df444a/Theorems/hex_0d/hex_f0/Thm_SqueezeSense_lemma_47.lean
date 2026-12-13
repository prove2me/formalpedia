-- Prove2me | Theorems.hex_0d.hex_f0.Thm_SqueezeSense_lemma_47
-- name    : SqueezeSense.lemma_47
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:49.03586+00:00
-- url     : https://prove2.me/theorems/0df0acf3-fa8c-5a71-82e3-61e48ea5331b
-- title:
--   Lemma 47 — every $T$-time tree barely distinguishes $p$ from $q$
-- statement:
--   Let $c\in[T]$ and let $p,q$ be distributions on $\{0,1\}^T$ whose marginals on every set of at most $T-c$ coordinates coincide. For every $T$-time tree $\mathcal T$,
--   $$\tfrac12\big\|P^{(\mathcal T)}_p-P^{(\mathcal T)}_q\big\|_1\le\frac{\|p-q\|_1}{2}\Big(\sum_{r=0}^{c-1}\binom Tr\Big)\exp\big(-\gamma_z(T-c+1)\big).$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 47, p. 93

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 47: let `c ∈ [T]` and `p`, `q` distributions on `{0,1}^T` whose marginals on every set of
at most `T - c` coordinates coincide. For every `T`-time tree `𝒯`,
`½‖P_p^{(𝒯)} - P_q^{(𝒯)}‖₁ ≤ (‖p - q‖₁/2) (Σ_{r=0}^{c-1} C(T, r)) exp(-γ_z (T - c + 1))`. -/
theorem lemma_47 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool))
    (hpq : MatchingMarginals (T - c) p q)
    (B : TTree) (hB : B.IsTTimeTree T) :
    (1 / 2 : ENNReal) * tInt (fun l => ediff (B.leafLaw (vz z) (htLaw p) l) (B.leafLaw (vz z) (htLaw q) l)) ≤
      ENNReal.ofReal (l1Dist p q / 2 * (∑ r ∈ Finset.range c, (T.choose r : ℝ)) *
        Real.exp (-gammaZ z * ((T : ℝ) - c + 1))) := by sorry

end SqueezeSense
