-- Prove2me | Theorems.hex_09.hex_c2.Thm_OracleDistill_corollary_12_2
-- name    : OracleDistill.corollary_12_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:51.417713+00:00
-- url     : https://prove2.me/theorems/09c2e6a5-e9d9-59f5-8f17-24d945205f4e
-- title:
--   Corollary 12.2 — threshold ηL/2: aggregation error for typical response errors
-- statement:
--   (Aggregation error under low-weight response errors; arXiv:2609.31596v1, Corollary 12.2, p. 49). Set the threshold to `w* = ηL/2`. If `p_t < 1/2` and the response error pattern is typical, `τ ∈ T`, then for all `x, y, f`, `ϵ_agg(x, y; f, τ) ≤ 2√m exp(−(1 − 2p_t)² ηL / (16(3 − 2p_t)))` (C8). The seed is a unit vector, `η = |⟨0^n|Θ_s⟩|²`, `p_t ∈ [0, 1/2)`, `m ≥ 1`.
--
--   Differences from the source:
--   - encoding: p_t < 1/2; τ ∈ T; m response bits → 0 ≤ p_t < 1/2, IsTypical p_t τ, m ≥ 1; the seed is a unit vector, η = |⟨0^n|Θ_s⟩|²; reason: p_t = 2p/3 is a rate; m ≥ 1 is the standing assumption (PDF 7)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 12.2, p. 49

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 12.2** (Aggregation error under low-weight response errors; arXiv:2609.31596v1,
Corollary 12.2, p. 49). Set the threshold to `w* = ηL/2`. If `p_t < 1/2` and the response error
pattern is typical, `τ ∈ T`, then for all `x, y, f`,
`ϵ_agg(x, y; f, τ) ≤ 2√m exp(−(1 − 2p_t)² ηL / (16(3 − 2p_t)))` (C8).
The seed is a unit vector, `η = |⟨0^n|Θ_s⟩|²`, `p_t ∈ [0, 1/2)`, `m ≥ 1`. -/
theorem corollary_12_2 {n m L : ℕ} (hm : 1 ≤ m) (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (pt : ℝ)
    (hpt0 : 0 ≤ pt) (hpt : pt < 1 / 2) (τ : Fin L → Bits m) (hτ : IsTypical pt τ)
    (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    epsAgg Θs L (matchedPower Θs * L / 2) f x y τ ≤
      2 * Real.sqrt m *
        Real.exp (-((1 - 2 * pt) ^ 2 * matchedPower Θs * L / (16 * (3 - 2 * pt)))) := by sorry

end OracleDistill
