-- Prove2me | Theorems.hex_2c.hex_37.Thm_InfoCausalityGW_corollary_1
-- name    : InfoCausalityGW.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:41.765624+00:00
-- url     : https://prove2.me/theorems/2c37b256-8077-5904-8c22-a0ca253bd971
-- title:
--   Corollary 1 — the contraction criterion implies single-copy IC
-- statement:
--   Any behaviour $P$ satisfying the conditions of Theorem 2 satisfies single-copy information causality (for any single-copy protocol): for every database length $n$, every database law and every general single-copy protocol, $\sum_sI(R_s:G_s|R_{<s})\le I(R,X,A:M')$.
--
--   Differences from the source:
--   - reading: single-copy information causality → SatisfiesIC n (fun _ : Fin 1 => P) for every n: general single-copy protocols, correlated-input inequality (22), right side I(R, X, A : M'); reason: Sec. V works with the correlated-input inequality and "any single-copy protocol"; it implies the single-copy form of Eq. (2)
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: D_KL(q‖p) = Σ q log(q/p) → klDiv with log₂ and the convention log(x/0) read as 0; reason: used only where supp q ⊆ supp p, where it is the divergence; homogeneous in the base
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Corollary 1, p. 9

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Corollary 1** (arXiv:2610.06604v1, p. 9). Any behaviour satisfying the conditions of
Theorem 2 satisfies single-copy information causality (for any single-copy protocol, every
database length and database law). -/
theorem corollary_1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (P : Behavior IA IB OA OB) (hP : ContractionCriterion P) (n : ℕ) :
    SatisfiesIC n (fun _ : Fin 1 => P) := by sorry

end InfoCausalityGW
