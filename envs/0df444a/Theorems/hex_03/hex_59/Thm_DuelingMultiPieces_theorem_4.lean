-- Prove2me | Theorems.hex_03.hex_59.Thm_DuelingMultiPieces_theorem_4
-- name    : DuelingMultiPieces.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:03.695907+00:00
-- url     : https://prove2.me/theorems/0359cb13-8507-5085-9c4a-e390d87a7148
-- title:
--   Theorem 4 — k ≥ 3 cuts, public rate: O(T^{(3+α)/4} k^{3/4} (log T)^{1/2}) upper and Ω(T^{(2+α)/3}/k) lower bound
-- statement:
--   **Upper bound.** Let $\alpha\in(-1,1)$ and $0<\delta\le\Delta$. There are a constant $C$ and, for each $k$, a deterministic Alice strategy (depending on $\alpha$) such that for every $c>0$ there is $T_0$ with: for every $k\ge3$, $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every Bob strategy whose regret on the played history is at most $cT^\alpha$, Alice's regret in the k-cut game is at most $C\,T^{(3+\alpha)/4}k^{3/4}(\log T)^{1/2}$.
--
--   **Lower bound** (for the same $\alpha\in(-1,1)$). There are $c>0$, $C'>0$ and $T_0$ such that for every $k\ge3$, every $T\ge T_0$, all $0<\delta\le\Delta$, every $v_A\in V(\delta,\Delta)$ and every deterministic Alice strategy, there are a Bob density $v_B$ (values in $[\delta/2,2\Delta]$, normalized) and a Bob strategy with regret at most $C'T^\alpha$ on the played history while Alice's regret is at least $c\,T^{(2+\alpha)/3}/k$. The lower bound is stated on the printed range $\alpha\in(-1,1)$; the paper's proof cites Proposition 5, which covers $\alpha\in(-1/2,1)$.
--
--   Differences from the source:
--   - reading: 'parameterized by α but independent of c' → α fixed first, then Alice's strategy and C, then ∀ c > 0 ∃ T₀; reason: quantifier order expressing the phrase; c is private to Bob, so only the threshold may depend on c
--   - reading: 'Bob's strategy guarantees his regret over horizon T is at most cT^α' (resp. c·f(T)) → hypothesis Reg_B ≤ c·T^α (resp. c·f(T)) on the history the pair plays at horizon T; reason: p. 4 defines 'ensures regret at most γ' on all T-round histories consistent with the pair; for pure strategies that is the one played history, and play at horizon T depends only on the strategies at T
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: O(·) with the k-dependence written in the bound (k ≥ 3) → C and T₀ chosen before k; Alice's strategy may use k; reason: the k-factor is part of the claim and may not be absorbed into the constant (p. 4: 'O(√(Tk) log(Tk))')
--   - reading: Ω(·) bound → ∃ c > 0 and T₀ chosen before k, δ, Δ, v_A and S_A; reason: the proofs' constants are absolute (Lemma 9, Lemma 13 and the choice of w); uniformity in k is part of the claim
--   - reading: 'there exists a Bob valuation' (model class V, constants δ, Δ unspecified: 'there exist constants Δ ≥ δ > 0', p. 2) → Bob's density is normalized with values in [δ/2, 2Δ] on [0,1]; reason: the lower-bound Bobs are built for a uniform Alice and transported by Lemma 1, eq. (15), p. 23: the spiked densities σ^k take values in [1/2, 2] (Lemma 8, p. 44); requiring v_B ∈ V(δ,Δ) would make the claim false for δ = Δ = 1 (V = {uniform}, Alice knows Bob)
--   - reading: an O(T^α)-regret strategy for Bob → a Bob strategy with Reg_B ≤ C'·T^α on the played history, C' > 0 chosen with c and T₀; reason: explicit constant for O(·); the constructed Bob may depend on T and on Alice's strategy (the proof simulates S_A)
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 4, p. 5

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Theorem 4** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 4, p. 5). Let `k ≥ 3`. Suppose Bob's strategy guarantees his regret
over horizon `T` is at most `cT^α`, for `α ∈ (−1, 1)` and `c > 0`. There exists a deterministic
strategy for Alice, parameterized by `α` but independent of `c`, that guarantees her regret is
`O(T^{(3+α)/4} k^{3/4} (log T)^{1/2})`. Moreover, for every Alice valuation and deterministic
Alice strategy, there exists a Bob valuation and an `O(T^α)`-regret strategy for Bob so that
Alice's regret is `Ω(T^{(2+α)/3} / k)`.

**Formalization Note.** Upper clause (Proposition 6): "Bob's strategy guarantees his regret over horizon `T` is at most `cT^α`" is the hypothesis
`Reg_B ≤ c·T^α` on the history the pair plays at horizon `T`. "Parameterized by α but independent
of c" is the quantifier order: `α` is fixed first, then Alice's strategy and `C`, then `c`, and only
the threshold `T₀` depends on `c`. `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. `C` and `T₀` are chosen
before `k ≥ 3`. Lower clause: `Ω(·)` is an explicit constant `c > 0`, chosen with the threshold `T₀` before `k`, the horizon,
`δ, Δ`, Alice's density and strategy. Bob's density may depend on the horizon `T` and on Alice's
strategy; it lies in the class the Lemma 1 transport produces from the spiked densities `σ^k`
(values in `[1/2, 2]`, Lemma 8, p. 44; eq. (15), p. 23): `δ/2 ≤ vB ≤ 2Δ`, `∫₀¹ vB = 1`. "An `O(T^α)`-regret strategy for Bob" is a Bob strategy with
`Reg_B ≤ C'·T^α` on the played history, for a constant `C'` chosen with `c` and `T₀`. It is stated on the printed range `α ∈ (−1, 1)`; the
paper's proof cites Proposition 5, which covers `α ∈ (−1/2, 1)` only (see HARD.md of the mission). -/
theorem theorem_4 (α : ℝ) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * (T : ℝ) ^ ((3 + α) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (T : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k →
      ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T) := by sorry

end DuelingMultiPieces
