-- Prove2me | Theorems.hex_01.hex_ae.Thm_DuelingMultiPieces_lemma_7
-- name    : DuelingMultiPieces.lemma_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:05.064122+00:00
-- url     : https://prove2.me/theorems/01aec3dc-143e-5e1b-a921-12d884fbb924
-- title:
--   Lemma 7 — k ≥ 3 cuts, Bob regret c·f(T): O(f(T)^{1/4} T^{3/4} k^{3/4} log^{1/2} T)
-- statement:
--   Let $0<\delta\le\Delta$ and let $f:\mathbb N\to\mathbb R$ satisfy $f(x)=o(x/\log^2x)$ and $f(x)\ge c_0x^\alpha$ eventually for some $\alpha>-1$ and $c_0>0$. There are a constant $C$ and, for each $k$, a deterministic Alice strategy such that for every $c>0$ there is $T_0$ with: for every $k\ge3$, $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every Bob strategy whose regret on the played history is at most $c\,f(T)$, Alice's regret in the k-cut game is at most $C\,f(T)^{1/4}T^{3/4}k^{3/4}\log^{1/2}T$.
--
--   Differences from the source:
--   - reading: f ∈ o(x/log² x) and f ∈ Ω(x^α) for some α > α₀; f known to both players; c private to Bob → IsLittleO along atTop; ∃ α > α₀, c₀ > 0 with c₀ x^α ≤ f(x) eventually; Alice's strategy and C chosen after f, before c; T₀ after c; reason: standard asymptotic notation (Knuth's Ω, a lower bound); f is public, c private
--   - reading: 'Bob's strategy guarantees his regret over horizon T is at most cT^α' (resp. c·f(T)) → hypothesis Reg_B ≤ c·T^α (resp. c·f(T)) on the history the pair plays at horizon T; reason: p. 4 defines 'ensures regret at most γ' on all T-round histories consistent with the pair; for pure strategies that is the one played history, and play at horizon T depends only on the strategies at T
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: O(·) with the k-dependence written in the bound (k ≥ 3) → C and T₀ chosen before k; Alice's strategy may use k; reason: the k-factor is part of the claim and may not be absorbed into the constant (p. 4: 'O(√(Tk) log(Tk))')
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 7, p. 40

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Lemma 7** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 7, p. 40). Let `k ≥ 3`. Let `f : ℕ → ℝ` be a function known to both
players such that `f(x) ∈ o(x/log² x)` and `f(x) ∈ Ω(x^α)` for some `α > −1`. Suppose Bob's
strategy guarantees his regret is at most `c·f(T)`, where `c > 0` is a constant private to Bob.
Then Alice has a deterministic strategy which guarantees her regret is
`O(f(T)^{1/4} T^{3/4} k^{3/4} log^{1/2} T)`.

**Formalization Note.** `f ∈ o(x/log² x)` is `Asymptotics.IsLittleO` along `atTop`; `f ∈ Ω(x^α)` is
`c₀ x^α ≤ f(x)` eventually, for some `c₀ > 0`. "Bob's strategy guarantees his regret is at most
`c·f(T)`" is the hypothesis `Reg_B ≤ c·f(T)` on the history the pair plays at horizon `T`; `c > 0`
is private to Bob, so Alice's strategy and `C` are chosen before `c`, and only the threshold `T₀`
depends on `c`. `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. The `k`-dependence is part of the claim: `C` and `T₀`
are chosen before `k ≥ 3` (Alice's strategy `SA k` may use `k`). -/
theorem lemma_7 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (f : ℕ → ℝ)
    (hf_o : f =o[Filter.atTop] (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ 2))
    (hf_Ω : ∃ α : ℝ, -1 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᶠ x : ℕ in Filter.atTop, c₀ * (x : ℝ) ^ α ≤ f x) :
    ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * f T →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * f T ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2) := by sorry

end DuelingMultiPieces
