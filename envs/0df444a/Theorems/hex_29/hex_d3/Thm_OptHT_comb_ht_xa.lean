-- Prove2me | Theorems.hex_29.hex_d3.Thm_OptHT_comb_ht_xa
-- name    : OptHT.comb_ht_xa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T22:56:34.902092+00:00
-- url     : https://prove2.me/theorems/29d3e099-28e8-582e-8df3-f194ee0145b7
-- title:
--   Composable CombHT secure against build-trace-adaptive lookups
-- statement:
--   (target). Regime split as in `comb_ht_x`: R0 halting machine; R1 the table of
--   `cuckoo_ht_x_trace` lifted to 990 registers, `HTSecureXA` from `HTSecureX` + the build-trace property
--   (same simulator and kernel, error `3ε + 2ε = 5ε ≤ n²ℓ^(-ℓ/2)`); R2 the CombHT instance from P1/P2 with
--   `comb_secure_inst_xa`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (CombHT), Section 9 (use inside the ORAM)

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_89.hex_1b.Def_OblivHTXA

namespace OptHT

open OblivRAM OblivHT OblivHT2 OblivHTXA

/-- **CombHT (Theorem 8.8) as used by OptORAMa (Remark 8.10, Construction 9.1), secure against
lookup strategies chosen after the build trace.** `OptHT.comb_ht_x` with `HTSecureX` replaced by
the stronger `HTSecureXA`: the same machines (tag `τ`, exported overflow-pile and merged stashes
of `4 (ℓ + 1)` slots each, `O(1)` Lookup, linear space) are `n² · ℓ^(-ℓ/2)`-secure even when the
keys looked up may depend on the build trace, as they do inside OptORAMa, where the outer
adversary sees the table's build trace before the table's first lookup. Here `ℓ = ⌊log₂ λ⌋` with
`λ ≥ 2^16`, `n ≥ ℓ^11`, `32 n ≤ 2^w`, `w ≥ (10 (⌊log₂ ℓ⌋ + 1))^4`. -/
theorem comb_ht_xa (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧
      HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140)
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140 * n) ∧
      HTSecureXA n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  sorry

end OptHT
