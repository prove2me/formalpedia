-- Prove2me | Theorems.hex_47.hex_70.Thm_InfoCausalityGW_proposition_D1
-- name    : InfoCausalityGW.proposition_D1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:41.982314+00:00
-- url     : https://prove2.me/theorems/4770b949-6d03-5366-a440-1f00b156c5c6
-- title:
--   Proposition D1 — IC in the Chaves–Majenz–Gross form (D1) for resources from S(3,2)
-- statement:
--   Every protocol using $c$ independent resources from $S(3,2)$ and a database of $n$ possibly correlated entries satisfies
--   $$\sum_{s=0}^{n-1}I(R_s:M',G_s)+\sum_{s=1}^{n-1}I(R_0:R_s|M',G_s)\le I(M:M')+\sum_{s=0}^{n-1}H(R_s)-H(R),\quad(D1)$$
--   $M$ Alice's message before the channel.
--
--   Differences from the source:
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
-- source:
--   arXiv:2610.06604v1, Proposition D1, p. 25

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition D1** (Generalisation of Theorem 4 to IC from [11]; arXiv:2610.06604v1, p. 25).
Every protocol using `c` independent resources from `S(3,2)` and a database of `n` possibly
correlated entries satisfies
`∑_{s=0}^{n−1} I(R_s : M', G_s) + ∑_{s=1}^{n−1} I(R_0 : R_s | M', G_s) ≤ I(M : M') +
∑_{s=0}^{n−1} H(R_s) − H(R)` (D1). -/
theorem proposition_D1 (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (n k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (hπ : π.IsValid) :
    (∑ s, mi (genLaw boxes pR π s) (fun ω => ω.2.2.1 s)
        (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1))) +
      (∑ s : Fin n, if h : 0 < s.val then
        cmi (genLaw boxes pR π s) (fun ω => ω.2.2.1 ⟨0, lt_trans h s.2⟩) (fun ω => ω.2.2.1 s)
          (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) else 0) ≤
    msgMI boxes pR π + (∑ s, ent pR (fun r => r s)) - ent pR (fun r => r) := by sorry

end InfoCausalityGW
