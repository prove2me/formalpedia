-- Prove2me | Theorems.hex_16.hex_61.Thm_DuelingMultiPieces_proposition_1
-- name    : DuelingMultiPieces.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:54.102806+00:00
-- url     : https://prove2.me/theorems/16610653-74c0-5d20-870c-9d337640fd9a
-- title:
--   Proposition 1 — O(√T log T) regret for 2 cuts against a myopic Bob
-- statement:
--   Let $k=2$ and $0<\delta\le\Delta$. Alice has a deterministic strategy (a function of her density and the horizon) and there are constants $C$ and $T_0$ such that for every $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every myopic Bob strategy for $v_B$, Alice's Stackelberg regret is at most $C\sqrt T\log T$.
--
--   Differences from the source:
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: Bob is myopic (tie-breaking unspecified) → the bound holds against every myopic Bob strategy (IsMyopic: Bob always takes a weakly preferred bin); reason: p. 4 leaves ties open; the proofs shift the final cuts so Bob strictly prefers his piece, so no tie rule is used
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 1, p. 11

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 1** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 1, p. 11). Let `k = 2` and suppose Bob is myopic. Then
Alice has a deterministic strategy that guarantees her Stackelberg regret is `O(√T log T)`.

**Formalization Note.** `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. The bound holds against every myopic Bob strategy (any
tie-breaking). -/
theorem proposition_1 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2), IsMyopic (kCutGame 2) vB SB →
          regA (kCutGame 2) vA vB (SA vA) SB T ≤ C * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by sorry

end DuelingMultiPieces
