-- Prove2me | Theorems.hex_40.hex_16.Thm_QAdvOpNorm_lemma_B_1
-- name    : QAdvOpNorm.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:25.281945+00:00
-- url     : https://prove2.me/theorems/40162d39-b3b5-5d99-b8ec-375037259f28
-- title:
--   Lemma B.1: M_{E(K)} maps L^(K)_P into L^(K)_{P+r}, and M_E maps L_P into L_{P+r}
-- statement:
--   The salted purified game operator raises the total database size by at most $r:=2(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})$: for every $P\ge0$, $M_{E(K)}L^{(K)}_P\subseteq L^{(K)}_{P+r}$ (for every base game in the QROM or QRPM, every $K\ge1$ and every salted online algorithm with at most $T$ Query$_S$ calls). For $K=1$ (remark after the proof): $M_EL_P\subseteq L_{P+r}$ for the base game.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: G_S (Definition 4.1): s ← [K], Sample^{H_s}, Query_S((s,t),(s′,x)) = Query^{H_s}(t,x) if s′ = s else H_{s′}(x), Verify^{H_s} → saltedGame G K: salt s in C (amplitude K^{−1/2}), copied into the public challenge and the adversary's query-salt register s′; a Query_S call runs the base call on H_s if s′ = s, otherwise one query of H_{s′} on a direct query register (x, u) of Pub; reason: for a general base game the Query^{H_s} registers live in the base public register; the separate direct register carries the H_{s′}(x) queries; the adversary can swap registers, so the experiments are the same
--   - encoding: M_{E(K)} L^(K)_P ⊆ L^(K)_{P+r} (on the oracle register; the input register A extends by the identity, §3.1) → (Π^(K)_{≤P} ⊗ I_A) v = v → (Π^(K)_{≤P+r} ⊗ I_A)(M_{E(K)} v) = M_{E(K)} v, and the same for M_E with Π_{≤P}; reason: membership in L_P(A) = L_P ⊗ H_A is invariance under Π_{≤P} ⊗ I_A
--   - encoding: the case K = 1 (L^(1)_P = L_P) → a second conjunct for the base game operator M_E with Π_{≤P}; reason: the remark after the proof states it in this form
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma B.1, p. 42

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma B.1 (arXiv:2609.37467v1, p. 42). The salted purified game operator raises the total
database size by at most `r := 2(T_Sample + T + T_Verify)`: for every `P ≥ 0`,
`M_{E(K)} L^(K)_P ⊆ L^(K)_{P+r}`. For `K = 1` (the remark after the proof, p. 42), the base-game
purified game operator satisfies `M_E L_P ⊆ L_{P+2(T_Sample+T+T_Verify)}`. Both inclusions are
stated with the input register `A` (`L_P(A) = L_P ⊗ H_A`), for both oracle models and both kinds of
game. -/
theorem lemma_B_1 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (T : ℕ) :
    (∀ (K : ℕ) (hK : 0 < K) (A : Type) [Fintype A] [DecidableEq A]
      (alg : OnlineAlg (SaltPub G K) T A), alg.WF → ∀ (P : ℕ)
      (v : (Fin K → Ω.space.F) × A → ℂ), tensorId A (saltedProjLe Ω K P) *ᵥ v = v →
        tensorId A (saltedProjLe Ω K (P + G.r T)) *ᵥ (avgSaltOp G K hK alg *ᵥ v) =
          avgSaltOp G K hK alg *ᵥ v) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      ∀ (P : ℕ) (v : Ω.space.F × A → ℂ), tensorId A (Ω.projLe P) *ᵥ v = v →
        tensorId A (Ω.projLe (P + G.r T)) *ᵥ (purOp G alg *ᵥ v) = purOp G alg *ᵥ v) := by sorry

end QAdvOpNorm
