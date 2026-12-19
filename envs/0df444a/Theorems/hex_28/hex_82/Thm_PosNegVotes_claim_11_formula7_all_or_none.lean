-- Prove2me | Theorems.hex_28.hex_82.Thm_PosNegVotes_claim_11_formula7_all_or_none
-- name    : PosNegVotes.claim_11_formula7_all_or_none
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:29.168681+00:00
-- url     : https://prove2.me/theorems/28820972-2b68-53ed-8882-03c991990768
-- title:
--   Claim 11 (proof of Proposition 10) — a minimiser of Formula (7) takes all or none of $C \setminus A_S \setminus D_S$
-- statement:
--   Assume Case 4 of the proof of Proposition 10: $|A_S| + |D_S| \ge k$, $|D_S| \le \frac{n-|S|}{n}k$ and $m - \frac{n-|S|}{n}k \le |A_S|$. Among the sets $T = T^+ \cup T^-$ with $D_S \subseteq T^+ \subseteq C \setminus A_S$, $|T^+| \le k$, $T^- \subseteq \neg A_S$ and $|T| \le \frac{n-|S|}{|S|}\mathrm{claim}(S)$, every set $T$ minimizing Formula (7) either contains all the candidates of $C \setminus A_S \setminus D_S$ or none of them.
--
--   Differences from the source:
--   - reading: “an optimal set T minimizing Formula (7)” in Case 4 → every minimiser of Formula (7) among the sets of the proof (D_S ⊆ T⁺ ⊆ C ∖ A_S, |T⁺| ≤ k, T⁻ ⊆ ¬A_S, |T| ≤ (n − |S|)/|S| · claim(S)), with claim(S) the printed five-case function; reason: the constraints are those imposed in the proof (PDF pp. 28–31: Formula (5), T⁺ ∩ A_S = ∅, T⁻ ⊆ ¬A_S, D_S first in T); the claim held for every minimiser in an exhaustive check of all parameters with m ≤ 11, n ≤ 9
--   - encoding: (n − |S|)/|S| undefined for S = ∅ → Lean value 0, so only T = ∅ is admissible and the claim holds trivially; reason: no instance of the source changes
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Claim 11 (proof of Proposition 10), PDF p. 31

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR

namespace PosNegVotes

/-- **Claim 11** (arXiv:2503.01985v2, proof of Proposition 10, Case 4, PDF p. 31): an optimal set
`T` minimizing Formula (7) either contains all the candidates from `C ∖ A_S ∖ D_S`, or none of
them.

Case 4 (PDF p. 30): `|A_S| + |D_S| ⩾ k`, `|D_S| ⩽ (n − |S|)/n · k` and `m − (n − |S|)/n · k ⩽ |A_S|`.
The sets `T = T⁺ ∪ ¬Tn` compete under the constraints of the proof (`IsCase4Admissible`:
`D_S ⊆ T⁺ ⊆ C ∖ A_S`, `|T⁺| ⩽ k`, `T⁻ ⊆ ¬A_S`, `|T| ⩽ (n − |S|)/|S| · claim(S)`), and "optimal"
means minimising Formula (7) among them; the claim is made for every minimiser.

**Formalization Note** Every group `S ⊆ V` is allowed. For `S = ∅` the factor `(n − |S|)/|S|` is
undefined; Lean's `x / 0 = 0` makes the bound `|T| ⩽ 0`, and the claim holds trivially there. -/
theorem claim_11_formula7_all_or_none {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V)
    (h4a : (E.k : ℝ) ≤ (E.commonApproved S).card + (E.commonDisapproved S).card)
    (h4d : ((E.commonDisapproved S).card : ℝ) ≤
      ((Fintype.card V : ℝ) - S.card) / Fintype.card V * E.k)
    (h4m : (Fintype.card C : ℝ) - ((Fintype.card V : ℝ) - S.card) / Fintype.card V * E.k ≤
      (E.commonApproved S).card)
    (Tp Tn : Finset C) (hT : E.IsCase4Admissible S Tp Tn)
    (hopt : ∀ Tp' Tn' : Finset C, E.IsCase4Admissible S Tp' Tn' →
      E.formula7 S Tp Tn ≤ E.formula7 S Tp' Tn') :
    (Finset.univ \ E.commonApproved S) \ E.commonDisapproved S ⊆ Tp ∨
      Disjoint ((Finset.univ \ E.commonApproved S) \ E.commonDisapproved S) Tp := by sorry

end PosNegVotes
