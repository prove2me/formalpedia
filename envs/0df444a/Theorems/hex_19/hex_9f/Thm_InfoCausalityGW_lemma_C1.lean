-- Prove2me | Theorems.hex_19.hex_9f.Thm_InfoCausalityGW_lemma_C1
-- name    : InfoCausalityGW.lemma_C1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:48.594344+00:00
-- url     : https://prove2.me/theorems/199f90d1-048f-5075-aee4-11736315f9e3
-- title:
--   Lemma C1 — mixing the box at one position preserves IC of a tuple
-- statement:
--   Let two tuples of independent boxes differ only at position $i$ ($P'$, resp. $P''$). If both satisfy IC in the sense of (C18) ($\Delta\le0$ for every database length, every database distribution and every deterministic protocol), so does the tuple with $\lambda P'+(1-\lambda)P''$ at position $i$, $0\le\lambda\le1$ (C20).
--
--   Differences from the source:
--   - reading: P′, P″ and the boxes P_j (behaviours of the Bell scenario) → hypotheses IsNonSignaling P′, P″ and IsNonSignaling (boxes j) for j ≠ i; reason: standing assumption of Sec. II: every behaviour considered is non-signalling, so the protocol laws (61) are probability laws
--   - encoding: deterministic adaptive protocol (Eqs. (19)-(20), (61)) with channel p(m'|r,a) → DetProtocol: decision trees (list of past outcomes ↦ next box and input) for Alice (per r) and Bob (per s, m'), each box measured once, guess f_G(s, m', b), stochastic chan r a m'; law (61); right side computed in Alice's side law p(r) p(m'|r,a) ∏ pA(a_j|x_j); reason: Eq. (20) choices are functions of the outcomes so far; measuring an unused box and ignoring it is no restriction; Alice's side law is the marginal of (61) for non-signalling boxes
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Lemma C1, p. 23

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma C1** (arXiv:2610.06604v1, p. 23). Let two tuples of independent non-signalling boxes
differ only at position `i` (`P'` resp. `P''`). If both satisfy IC in the sense of (C18)
(`Δ ≤ 0` for every database length, database law and deterministic protocol), so does the tuple
with `λ P' + (1 − λ) P''` at position `i`, `0 ≤ λ ≤ 1`. -/
theorem lemma_C1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (c : ℕ) (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c)
    (hboxes : ∀ j, j ≠ i → IsNonSignaling (boxes j))
    (P' P'' : Behavior IA IB OA OB) (hP' : IsNonSignaling P') (hP'' : IsNonSignaling P'')
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (h' : TupleIC (Function.update boxes i P')) (h'' : TupleIC (Function.update boxes i P'')) :
    TupleIC (Function.update boxes i (lam • P' + (1 - lam) • P'')) := by sorry

end InfoCausalityGW
