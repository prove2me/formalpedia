-- Prove2me | Theorems.hex_03.hex_e5.Thm_EqualPay_lemma_5_6
-- name    : EqualPay.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:45.445189+00:00
-- url     : https://prove2.me/theorems/03e53f37-f380-57b5-a374-f1cdae365b99
-- title:
--   Lemma 5.6 — the line-17 contract of Algorithm 3 is equal-pay with total payment ≤ 3/4
-- statement:
--   For every input $(\alpha^\star,S^\star)$ of Algorithm 3 (a contract with $\sum_i\alpha^\star_i<1$, $S^\star\in NE(\alpha^\star)$) and every run returning in line 17, the returned $\alpha$ is equal-pay and $\sum_i\alpha_i\le3/4$.
--
--   Differences from the source:
--   - encoding: the output of Algorithm 3 → every run of the relation IsAlg3Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 5.6, p. 25

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 5.6** (arXiv:2601.15478v2, p. 25). The contract `α` returned in line 17 of Algorithm 3 is equal-pay, and
`Σ_i α_i ≤ 3/4`.

**Formalization Note** For every input `(α⋆, S⋆)` of Algorithm 3 (a contract with `Σ α⋆ < 1` and `S⋆ ∈ NE(α⋆)`)
and every run that returns in line 17 (any ordering ties and any choice in line 15). -/
theorem lemma_5_6 {n m : ℕ} (I : Instance n m) (hI : I.IsValid)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large = none) :
    IsEqualPay tr.out ∧ ∑ i, tr.out i ≤ 3 / 4 := by sorry

end EqualPay
