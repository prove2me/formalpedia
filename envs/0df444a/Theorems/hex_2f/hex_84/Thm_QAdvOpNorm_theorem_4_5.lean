-- Prove2me | Theorems.hex_2f.hex_84.Thm_QAdvOpNorm_theorem_4_5
-- name    : QAdvOpNorm.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:08.692926+00:00
-- url     : https://prove2.me/theorems/2f8401c7-728f-52bd-b81a-e05cb752ad1d
-- title:
--   Theorem 4.5: salting for (γ, ∆)-diffuse games, Adv^QAI_{G_S}(S, T) ≤ √2(τ_T + κ(Sr/(K∆))^γ)
-- statement:
--   Fix $T\ge0$ and suppose the base game $G$ (QROM or QRPM) is $(\gamma,\Delta)$-diffuse at query budget $T$ with parameters $\tau_T$ and $\kappa$. Put $r:=2(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})$. Then for every integer $S\ge0$ and salt-space size $K\ge1$,
--   $$\mathrm{Adv}^{QAI}_{G_S}(S,T)\le\sqrt2\Big(\tau_T+\kappa\Big(\frac{Sr}{K\Delta}\Big)^\gamma\Big),$$
--   for both search and decision games.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: G_S (Definition 4.1): s ← [K], Sample^{H_s}, Query_S((s,t),(s′,x)) = Query^{H_s}(t,x) if s′ = s else H_{s′}(x), Verify^{H_s} → saltedGame G K: salt s in C (amplitude K^{−1/2}), copied into the public challenge and the adversary's query-salt register s′; a Query_S call runs the base call on H_s if s′ = s, otherwise one query of H_{s′} on a direct query register (x, u) of Pub; reason: for a general base game the Query^{H_s} registers live in the base public register; the separate direct register carries the H_{s′}(x) queries; the adversary can swap registers, so the experiments are the same
--   - encoding: Λ = Σ_{j=1}^{N} jΠ_{=j} (functions), Λ^perm = Σ_{j=1}^{N−1} jΠ^perm_{=j} → BaseModel.Lam = Σ_{j=0}^{N} j Π_{=j}; reason: the j = 0 term vanishes and Π^perm_{=N} = 0 because L^perm_{N−1} is the whole space; same operator
--   - encoding: salt space [K], K ≥ 1 → parameters N, M (K) are naturals with 0 < N, 0 < M (0 < K); reason: the paper's N, M, K ≥ 1 (p. 25: "For all K, N, M ≥ 1")
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Theorem 4.5, p. 23

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Theorem 4.5 (Salting for `(γ, ∆)`-diffuse games; arXiv:2609.37467v1, p. 23). Fix `T ≥ 0`
and suppose that the base game `G` (QROM or QRPM) is `(γ, ∆)`-diffuse at query budget `T` with
parameters `τ_T` and `κ`. Put `r := 2(T_Sample + T + T_Verify)`. Then for every integer `S ≥ 0` and
salt-space size `K ≥ 1`, `Adv^QAI_{G_S}(S, T) ≤ √2 (τ_T + κ (Sr/(K∆))^γ)`, for both search and
decision games. -/
theorem theorem_4_5 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ) (γ Δ τ κ : ℝ)
    (hD : IsDiffuse Ω G T γ Δ τ κ) (S K : ℕ) (hK : 0 < K) :
    advQAI (saltedGame G K hK) S T ≤
      Real.sqrt 2 * (τ + κ * ((S * G.r T : ℝ) / (K * Δ)) ^ γ) := by sorry

end QAdvOpNorm
