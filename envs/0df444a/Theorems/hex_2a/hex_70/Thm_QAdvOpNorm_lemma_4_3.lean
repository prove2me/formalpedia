-- Prove2me | Theorems.hex_2a.hex_70.Thm_QAdvOpNorm_lemma_4_3
-- name    : QAdvOpNorm.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:58.093646+00:00
-- url     : https://prove2.me/theorems/2a705791-5dff-56d0-943e-8670b6eafde3
-- title:
--   Lemma 4.3: fixed-salt reduction — (i) zero local database is a uniform base-game experiment; (ii) f(⟨Λ⟩)-bounds transfer to f(⟨Λ_s⟩)
-- statement:
--   Fix a challenge salt $s\in[K]$ (base game in the QROM or QRPM, at most $T$ Query calls).
--
--   (i) If $|\psi\rangle\in\mathrm{im}\,\Pi_{s,=0}$, the fixed-salt experiment is a valid base-game experiment for the uniform oracle $H_s$, with all remaining registers included in the internal register and with at most $T$ queries to Query$^{H_s}$: for every salted online algorithm and auxiliary register there is a base-game online algorithm $A'$ (at most $T$ possibly controlled calls) with input register (other oracle registers) $\otimes$ (input register) $\otimes$ (auxiliary register) such that every $|\psi\rangle\in\mathrm{im}\,\Pi_{s,=0}$ factors as $|\psi\rangle=|\Omega_F\rangle_{O_s}\otimes|\chi\rangle$ and $\langle\psi|M_{E_s}|\psi\rangle=\mathbb E_{H_s}\langle\chi|E'^{H_s}|\chi\rangle$.
--
--   (ii) If a real function $f$ satisfies $|\langle\phi|M_E|\phi\rangle|\le f(\langle\phi|\Lambda|\phi\rangle)$ (13) for every $T$-query base-game adversary with induced family $E$ and every unit vector $|\phi\rangle$ on the purified-oracle and auxiliary registers, then every unit vector $|\psi\rangle$ on the salt-indexed oracle and auxiliary registers satisfies $|\langle\psi|M_{E_s}|\psi\rangle|\le f(\langle\psi|\Lambda_s|\psi\rangle)$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: G_S (Definition 4.1): s ← [K], Sample^{H_s}, Query_S((s,t),(s′,x)) = Query^{H_s}(t,x) if s′ = s else H_{s′}(x), Verify^{H_s} → saltedGame G K: salt s in C (amplitude K^{−1/2}), copied into the public challenge and the adversary's query-salt register s′; a Query_S call runs the base call on H_s if s′ = s, otherwise one query of H_{s′} on a direct query register (x, u) of Pub; reason: for a general base game the Query^{H_s} registers live in the base public register; the separate direct register carries the H_{s′}(x) queries; the adversary can swap registers, so the experiments are the same
--   - reading: (i) "the fixed-salt experiment is a valid base-game experiment for the uniform oracle H_s, with all remaining registers included in the internal register" → ∃ base-game online algorithm alg′ on input register ({t ≠ s} → F) × A × Aux (chosen before ψ) such that every ψ with (Π_{s,=0} ⊗ I)ψ = ψ factors as ψ = |Ω_F⟩_{O_s} ⊗ χ and ⟨ψ|M_{E_s} ⊗ I|ψ⟩ = (1/|F|) Σ_{H_s} ⟨χ|E′^{H_s}|χ⟩; reason: the printed phrase has no formula; this is the content used in Eqs. (14) and (17) (p. 21–22): the fixed-salt expectation is a uniform base-game expectation from an H_s-independent input
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Lemma 4.3, p. 21

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Lemma 4.3 (arXiv:2609.37467v1, p. 21). Fix a challenge salt `s ∈ [K]`.

(i) If `|ψ⟩ ∈ im Π_{s,=0}`, the fixed-salt experiment is a valid base-game experiment for the
uniform oracle `H_s`, with all remaining registers (the other oracle registers `O_t`, `t ≠ s`, the
input register and the auxiliary register) included in the internal register and with at most `T`
queries to `Query^{H_s}`: there is a base-game online algorithm `A′` with at most `T` (controlled)
`Query` calls on that register such that `|ψ⟩ = |Ω_F⟩_{O_s} ⊗ |χ⟩` with `|χ⟩` independent of
`H_s`, and `⟨ψ|M_{E_s}|ψ⟩ = E_{H_s}⟨χ|E′^{H_s}|χ⟩` (the uniform base-game expectation of `A′`
from the input `|χ⟩`).

(ii) If a real function `f` satisfies `|⟨φ|M_E|φ⟩| ≤ f(⟨φ|Λ|φ⟩)` (13) for every `T`-query base-game
adversary with induced family `E` and every unit vector `|φ⟩` on the purified-oracle and auxiliary
registers, then every unit vector `|ψ⟩` on the salt-indexed oracle and auxiliary registers
satisfies `|⟨ψ|M_{E_s}|ψ⟩| ≤ f(⟨ψ|Λ_s|ψ⟩)`. -/
theorem lemma_4_3 (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (K : ℕ) (hK : 0 < K)
    (s : Fin K) (T : ℕ) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A), alg.WF →
      ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux],
      ∃ alg' : OnlineAlg G.Pub T (({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux), alg'.WF ∧
        ∀ ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ,
          tensorId Aux (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ = ψ →
          ∃ χ : ({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux → ℂ,
            (∀ H a x, ψ ((H, a), x) = unifAmp Ω.space.F * χ (fun t => H t.1, a, x)) ∧
            expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ =
              (1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, expect (gameOp G alg' H) χ) ∧
    (∀ f : ℝ → ℝ,
      (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
        ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux] (φ : (Ω.space.F × A) × Aux → ℂ),
          IsUnitVec φ →
          ‖expect (tensorId Aux (purOp G alg)) φ‖ ≤
            f (expect (tensorId Aux (tensorId A Ω.Lam)) φ).re) →
      ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A), alg.WF →
        ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
          (ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ), IsUnitVec ψ →
          ‖expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ‖ ≤
            f (expect (tensorId Aux (tensorId A (saltLam Ω K s))) ψ).re) := by sorry

end QAdvOpNorm
