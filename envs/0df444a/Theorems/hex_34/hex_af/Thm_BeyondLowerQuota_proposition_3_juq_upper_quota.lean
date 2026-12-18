-- Prove2me | Theorems.hex_34.hex_af.Thm_BeyondLowerQuota_proposition_3_juq_upper_quota
-- name    : BeyondLowerQuota.proposition_3_juq_upper_quota
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:47.239602+00:00
-- url     : https://prove2.me/theorems/34afedf7-a305-5704-947a-bbc6c3f3a184
-- title:
--   Proposition 3 — on apportionment instances JUQ is equivalent to apportionment upper quota
-- statement:
--   Let $(A,k)$ be an apportionment instance and $W\subseteq C$ a committee with $|W|\le k$. Then $W$ satisfies JUQ if and only if every party $P_\ell$ receives $a_\ell(W)\le\lceil q(P_\ell)\rceil$ seats.
--
--   Differences from the source:
--   - generalization: an outcome W of an apportionment rule (|W| = k) → every committee W ⊆ C with |W| ≤ k; reason: the proof (PDF p. 9) considers any committee of size at most k; it specializes to outcomes of size k
--   - encoding: parties P_ℓ and seats a_ℓ(W) → party i = voters with ballot A_i, seats sat W i, quantified over voters i; reason: every party is the party of each of its members; the same family of conditions
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 3, printed p. 8 (PDF p. 9)

import Mathlib
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Proposition 3** (arXiv:2606.19968v1, printed p. 8, PDF p. 9). For apportionment instances,
JUQ is equivalent to apportionment upper quota: a committee `W` (`|W| ≤ k`) of an apportionment
instance satisfies JUQ if and only if every party `P_ℓ` has `a_ℓ(W) ≤ ⌈q(P_ℓ)⌉`. -/
theorem proposition_3_juq_upper_quota (E : Election V C) (hE : E.IsApportionment)
    (W : Finset C) (hW : W.card ≤ E.k) : E.JUQ W ↔ E.AppUpperQuota W := by sorry

end BeyondLowerQuota
