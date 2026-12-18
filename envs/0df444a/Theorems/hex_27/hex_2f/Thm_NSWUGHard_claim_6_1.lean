-- Prove2me | Theorems.hex_27.hex_2f.Thm_NSWUGHard_claim_6_1
-- name    : NSWUGHard.claim_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:22.048921+00:00
-- url     : https://prove2.me/theorems/272f340b-81c9-5764-a7b0-fb0d1c43d516
-- title:
--   Claim 6.1 — |B'| ≤ ε|B| for every feasible allocation of the GAP reduction (NO case)
-- statement:
--   Let $(A\cup B,E,\Pi,[R])$ be a left- and right-regular unique games instance with $R\ge1$ in the NO case for $\delta=\varepsilon\tau^2/(8d)$, with $\varepsilon\in(0,1)$, an integer $d\ge1$ and $\tau>0$. In the GAP instance of Theorem 1.3 (the Theorem 4.1 reduction with large goods valued $c/(|A|3^R)$, large goods of size $1$, all other goods of positive sizes such that every bundle without a large good has size at most $1$, capacities $1$), let $X$ be any feasible allocation, $f_a(x)=1$ iff $(a,x)$ receives a large good it values at $c/(|A|3^R)$, $f_b$ and $B'$ as in Claim 4.2. Then $|B'|\le\varepsilon|B|$.
--
--   Differences from the source:
--   - generalization: d and τ given by Theorem 2.6 for η'_ε and ε → every integer d ≥ 1 and real τ > 0; reason: the proof (that of Claim 4.2) uses only Lemma 2.4 and the NO case for δ = ετ²/(8d)
--   - generalization: ε a rational constant with ε < 0.01 (proof of Theorem 1.3) → every real ε ∈ (0, 1); reason: the claim's proof does not use rationality or ε < 0.01
--   - reading: "a positive size small enough that any bundle that does not contain a large good has size at most 1" → every size function satisfying this specification (universally quantified); reason: the paper does not fix the sizes; the claim holds for each admissible choice
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Claim 6.1, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_cf.hex_70.Def_NSWUGHard_GapReduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes
import Definitions.hex_7a.hex_4d.Def_NSWUGHard_Objectives

noncomputable section
open Classical

namespace NSWUGHard

open UGInstance

/-- **Claim 6.1** (arXiv:2605.27098v2, proof of Theorem 1.3, p. 21): `|B'| ≤ ε|B|`.
Context: `L` has a positive label count and is a left- and right-regular unique games instance in
the NO case for
`δ = ετ²/(8d)`; the GAP instance is the reduction instance with large goods valued
`c/(|A|3^R)`, sizes `s` as specified (large goods size `1`, other goods positive sizes with every
bundle without a large good of size at most `1`) and all capacities `1`; `X` is any feasible
allocation; `f_a(x) = 1` iff `(a, x)` receives a large good it values at `c/(|A|3^R)`; `f_b` and
`B'` are as in Claim 4.2. Here `d ≥ 1` and `τ > 0` are arbitrary (the paper takes those of
Theorem 2.6). -/
theorem claim_6_1 (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hd : 1 ≤ d)
    (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (s : L.RGood (ε * τ ^ 2 / (8 * d)) → ℝ) (hs : L.GapSizeSpec s)
    (X : Allocation L.RAgent (L.RGood (ε * τ ^ 2 / (8 * d))))
    (hfeas : GapFeasible s (fun _ => (1 : ℝ)) X) :
    ((L.goodNodes (L.fA X) d τ).card : ℝ) ≤ ε * (L.nB : ℝ) := by sorry

end NSWUGHard
