-- Prove2me | Theorems.hex_36.hex_8f.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_zpow_block_le
-- name    : GroundTheory.PAdicHodge.SenTateChar.sum_zpow_block_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:42.388713+00:00
-- url     : https://prove2.me/theorems/368ffdd8-64e8-5072-a7e8-5d9091020d11
-- title:
--   Sen Tate Char: sum zpow block le
-- statement:
--   The Sen Tate Char construction uses the sum zpow block le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L185-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L185-L223

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.sum_zpow_block_le (μ : ℕ → ℕ) (hμ : Monotone μ) {e n₀ : ℕ}
    (hper : ∀ n, n₀ ≤ n → μ (n + e) = μ n + 1) {N k : ℕ} (hN : k + 1 ≤ μ (N + 1)) {b : ℝ}
    (hb : 1 ≤ b) : ∀ q : ℕ, n₀ + e * q ≤ N →
      (e : ℝ) * ∑ i ∈ Finset.range q, b ^ ((k : ℤ) - i) ≤
        ∑ j ∈ Finset.Ioc (N - e * q) N, b ^ (μ j : ℤ)
  := by sorry
