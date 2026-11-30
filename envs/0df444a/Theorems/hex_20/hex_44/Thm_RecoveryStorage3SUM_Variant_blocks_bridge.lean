-- Prove2me | Theorems.hex_20.hex_44.Thm_RecoveryStorage3SUM_Variant_blocks_bridge
-- name    : RecoveryStorage3SUM.Variant.blocks_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:57.546784+00:00
-- url     : https://prove2.me/theorems/2044e16f-dd12-4d57-af29-2ec0bd4d3824
-- title:
--   Contiguous coin blocks versus scattered coins
-- statement:
--   Let blocks $x$ in a duplicate-free list be given, block $x$ consisting of $\ell_x$ draws uniform on $[P_x]$. Drawing the blocks one after another from a coin sequence gives the same law as reading block $x$, draw $t$, from the coin at position $\langle\mathrm{code}(x),t\rangle$ (Cantor pairing) of a fresh uniform coin sequence, for any injective code: for every event $E$ the two probabilities agree.
--
--   This lets the coins of the $JKL$ Fiat–Naor structures be analyzed as independent families indexed by the structure.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1 line 8, p.7 (independent randomness of the FN structures)

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, measure theory]** The coin blocks drawn contiguously by `blocksS` have the same law as
the blocks read at the scattered positions `Nat.pair (code x) t` of a fresh coin sequence. -/
theorem blocks_bridge {ι : Type} [DecidableEq ι] (len P : ι → ℕ) (code : ι → ℕ)
    (hcode : Function.Injective code) (order : List ι) (hord : order.Nodup)
    (E : (ι → ℕ → ℕ) → Prop) :
    (blocksS len P order).prob E =
      (coinLaw {ω : Coins | E fun x t =>
        if x ∈ order ∧ t < len x then draw (ω (Nat.pair (code x) t)) (P x) else 0}).toReal := by sorry

end RecoveryStorage3SUM.Variant
