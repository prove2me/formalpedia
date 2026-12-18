-- Prove2me | Theorems.hex_1a.hex_5e.Thm_OracleDistill_lemma_34
-- name    : OracleDistill.lemma_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:48.945926+00:00
-- url     : https://prove2.me/theorems/1a5ed7fd-9e0a-56f3-83b9-2c5293885183
-- title:
--   Lemma 34 — Construction 3: high-weight Z expectations decay at rate 3α+α²/2+H(2α)/2
-- statement:
--   (Expectation of high-weight `Z` strings under Construction 3; arXiv:2609.31596v1, Lemma 34, p. 78). For any constant `α ∈ (0, 0.16]`, any function `ξ(n) ≥ 1` with `log ξ(n) = o(n)`, and all sufficiently large `n`, the seed state of Theorem 6 satisfies, for every `e` with `2r < |e| ≤ n − 2r`, `|⟨Θ_s|Z^e|Θ_s⟩| ≤ (ξ(n) + ((1−α)/α)√(n+1)(2√2 + 8√(αn) + 8ξ(n))) 2^{−n(3α + α²/2 + H(2α)/2)}` (E54). (The seed state of Theorem 6 is the Construction 3 state `c3Seed`; `r = ⌊αn⌋`.)
--
--   Differences from the source:
--   - reading: "the seed state of Theorem 6" → c3Seed n α ξ, the explicit Construction 3 state; reason: reading R7 of the brief
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 34, p. 78

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 34** (Expectation of high-weight `Z` strings under Construction 3; arXiv:2609.31596v1,
Lemma 34, p. 78). For any constant `α ∈ (0, 0.16]`, any function `ξ(n) ≥ 1` with `log ξ(n) = o(n)`,
and all sufficiently large `n`, the seed state of Theorem 6 satisfies, for every `e` with
`2r < |e| ≤ n − 2r`,
`|⟨Θ_s|Z^e|Θ_s⟩| ≤ (ξ(n) + ((1−α)/α)√(n+1)(2√2 + 8√(αn) + 8ξ(n))) 2^{−n(3α + α²/2 + H(2α)/2)}`
(E54). (The seed state of Theorem 6 is the Construction 3 state `c3Seed`; `r = ⌊αn⌋`.) -/
theorem lemma_34 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ e : Bits n, 2 * Nat.floor (α * n) < weight e →
      weight e ≤ n - 2 * Nat.floor (α * n) →
        ‖ip (c3Seed n α ξ) (zStr e *ᵥ c3Seed n α ξ)‖ ≤
          (ξ n + (1 - α) / α * Real.sqrt (n + 1) *
            (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n)) *
          (2 : ℝ) ^ (-((n : ℝ) * (3 * α + α ^ 2 / 2 + H2 (2 * α) / 2))) := by sorry

end OracleDistill
