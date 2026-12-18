-- Prove2me | Theorems.hex_3d.hex_21.Thm_GradDynFPA_proposition_D_5
-- name    : GradDynFPA.proposition_D_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:24.141924+00:00
-- url     : https://prove2.me/theorems/3d2179d0-470c-52b0-9027-2849143d48e3
-- title:
--   Proposition D.5 — when v₁ = v₂ + 1, buyer 1's bid v₂ − 2 vanishes in time average with no assumption on buyers j ≥ 3
-- statement:
--   Let $N \ge 2$ buyers have positive integer values $v_1 \ge \dots \ge v_N$ with $v_1 = v_2 + 1$. There is a constant $C$, depending only on $N$ and $v$, such that whenever buyers 1 and 2 run online gradient ascent for $T \ge 1$ periods with their own positive non-increasing step sizes $\eta_{1t}, \eta_{2t}$ and buyers $j \ge 3$ play arbitrarily,
--   $$\frac1T\sum_{t=1}^T x^t_1(v_2 - 2) \le \sqrt{C\sum_{i=1,2}\Big(\frac{1}{T\eta_{iT}} + \frac1T\sum_{t=1}^T\eta_{it}\Big)}$$
--   (with $x_1(v_2 - 2) := 0$ when $v_2 < 2$). So the time-average probability that buyer 1 bids $v_2 - 2$ is $o(1)$ when $1/\eta_{iT}$ and $\sum_t\eta_{it}$ are $o(T)$.
--
--   Differences from the source:
--   - reading: Corollary D.4 / Proposition D.5 state no condition on the values → v₁ = v₂ + 1 is a hypothesis; reason: Appendix D.6 treats exactly this case (p. 40: "the case when v₁ = v₂ + 1"); for v₁ = v₂ Remark 2 gives an equilibrium at v₂ − 2, and the proof uses the payoffs 3, 2, 1 of the bids v₂ − 2, v₂ − 1, v₂
--   - reading: "1/η_{iT}, ∑_{t=1}^T η_{iT} = o(T)" → ∑_{t=1}^T η_{it}; reason: typo for the sum of the step sizes, as in Theorem 5.1
--   - generalization: "in time average, buyer 1 chooses the bid v₂ − 2 with probability o(1)" → the explicit bound √(C·E(T)), C depending only on N and v, for every T ≥ 1, step sizes, initial points and play of buyers j ≥ 3; reason: the proof ends with exactly this bound (p. 43); it implies the o(1) claim under the printed o(T) hypotheses
--   - reading: buyers 1 & 2 implement online gradient ascent → own step sizes for buyers 1 and 2; buyers j ≥ 3 unconstrained; reason: the paragraph before the proposition: no assumption on the behaviour of buyers j > 2 (p. 41)
--   - encoding: x₁(v₂ − 2) → ∑ of x₁(b) over the bids b with b.val + 2 = v₂ (empty when v₂ < 2); reason: no truncated subtraction; same value
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition D.5, p. 41 (PDF 41); proof pp. 41–43

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil

/-!
# Proposition D.5 — buyer 1's bid `v₂ − 2` vanishes in time average when `v₁ = v₂ + 1`

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition D.5, p. 41 (PDF 41); proof pp. 41–43.

Buyers are `Fin N` (buyer 1 is `0`, buyer 2 is `1`); buyer `i` bids in `Fin (v i)`.
-/

namespace GradDynFPA

open Finset

/-- **Proposition D.5** (arXiv:2606.05108v1, p. 41). Let `N ≥ 2` buyers have positive integer values
`v₁ ≥ ⋯ ≥ v_N` with `v₁ = v₂ + 1` (the standing case of Appendix D.6). There is a constant `C`
(depending only on `N` and `v`) such that, whenever buyers 1 and 2 run online gradient ascent for
`T ≥ 1` periods with their own positive non-increasing step sizes `η₁ₜ, η₂ₜ` and buyers `j ≥ 3` play
arbitrarily (no assumption on them),
`(1/T) ∑_{t ≤ T} x₁ᵗ(v₂ − 2) ≤ √(C ∑_{i=1,2} (1/(T η_{iT}) + (1/T) ∑_{t ≤ T} η_{it}))`
(with `x₁(v₂ − 2) = 0` when `v₂ < 2`); so the time-average probability that buyer 1 bids `v₂ − 2`
is `o(1)` when `1/η_{iT}` and `∑_t η_{it}` are `o(T)`. -/
theorem proposition_D_5 (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (hv12 : v p1 = v p2 + 1) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Fin 2 → ℕ → ℝ) (x : ℕ → Profile (fun i => Fin (v i))),
      IsOGARun (fpaUtil v) (fpaBlocks N) η T x →
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
            ∑ b ∈ univ.filter (fun b : Fin (v p1) => b.val + 2 = v p2),
              x t p1 b ≤
          Real.sqrt (C * ∑ k : Fin 2,
            (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t)) := by sorry

end GradDynFPA
