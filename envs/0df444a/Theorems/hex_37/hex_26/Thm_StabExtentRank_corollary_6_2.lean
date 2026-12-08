-- Prove2me | Theorems.hex_37.hex_26.Thm_StabExtentRank_corollary_6_2
-- name    : StabExtentRank.corollary_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:10.60359+00:00
-- url     : https://prove2.me/theorems/3726fc28-eab0-56bd-818c-6fa65fdf8eb9
-- title:
--   Corollary 6.2 — fidelity forces nearly quadratic rank
-- statement:
--   There is a universal $c>0$ with the following two properties.
--
--   1. For a normalized state $|\phi\rangle$ and $0\le\delta<1$, if $L=\log_2\big((1-\delta^2)/F_S(|\phi\rangle)\big)\ge1$, then
--   $$\chi_\delta(|\phi\rangle)\ge c\,\frac{L^2}{\log_2(1+L)}.\tag{6.3}$$
--   2. If normalized $|v\rangle,|\phi\rangle$ satisfy $|\langle\phi,v\rangle|^2\ge\alpha>0$ and $L=\log_2(\alpha/F_S(|\phi\rangle))\ge1$, then $\chi(|v\rangle)\ge cL^2/\log_2(1+L)$.
--
--   Low stabilizer fidelity thus forces nearly quadratic approximate rank.
--
--   Differences from the source:
--   - encoding: α with |⟨ϕ,v⟩|² ≥ α and L = log₂(α/F_S(ϕ)) → 0 < α; reason: log₂ of a nonpositive number is undefined in the paper; Lean's logb would read |α|, so the case α ≤ 0 is excluded
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 6.2, p. 20

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 6.2 (Fidelity forces nearly quadratic rank; arXiv:2610.06819v1, p. 20). There is a
universal `c > 0` such that: for a normalized `ϕ` and `0 ≤ δ < 1`, if
`L = log₂((1 - δ²)/F_S(ϕ)) ≥ 1` then `χ_δ(ϕ) ≥ c L² / log₂(1 + L)` (eq. (6.3)); and if normalized
`v, ϕ` satisfy `|⟨ϕ, v⟩|² ≥ α` (`α > 0`) and `L = log₂(α / F_S(ϕ)) ≥ 1`, then
`χ(v) ≥ c L² / log₂(1 + L)`. -/
theorem corollary_6_2 :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n : ℕ) (ϕ : QState n), normSq ϕ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        ∀ L : ℝ, L = Real.logb 2 ((1 - δ ^ 2) / stabFid ϕ) → 1 ≤ L →
          c * L ^ 2 / Real.logb 2 (1 + L) ≤ (approxRank δ ϕ : ℝ)) ∧
      (∀ (n : ℕ) (v ϕ : QState n), normSq v = 1 → normSq ϕ = 1 → ∀ α : ℝ, 0 < α →
        α ≤ ‖inner ϕ v‖ ^ 2 →
        ∀ L : ℝ, L = Real.logb 2 (α / stabFid ϕ) → 1 ≤ L →
          c * L ^ 2 / Real.logb 2 (1 + L) ≤ (stabRank v : ℝ)) := by sorry

end StabExtentRank
