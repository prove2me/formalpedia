-- Prove2me | Theorems.hex_30.hex_d7.Thm_TaoFivePrimes_rh_moment_256_259_rounding
-- name    : TaoFivePrimes.rh_moment_256_259_rounding
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-27T19:13:21.487034+00:00
-- url     : https://prove2.me/theorems/30d79409-9a4c-46e9-ac0d-20ac7f59b6a1
-- title:
--   Exact rounded cached Mellin values for moments 256–259
-- statement:
--   For each moment index $256\le j\le259$, let $C_j$ be the stored integer and let $\widetilde Q_j=3\widetilde N_j/D_j$ be the cached rational Mellin rule. Then
--
--   $$
--   C_j\le10^{64}\widetilde Q_j<C_j+1.
--   $$
--
--   This exact integer rounding certificate is a numerical input to a moment enclosure. It does not alone assert an error bound for the true Mellin moment.
-- source:
--   Exact integer computation from the rational Mellin and theta-jet framework of sometik179, Prove2Me c9908072-d99a-4431-aad8-a72c6352619a, https://prove2.me/submissions/c9908072-d99a-4431-aad8-a72c6352619a; theta/Mellin foundations by Gabewhigham. The listed rounded indices are new.

import Definitions.hex_83.hex_1d.Def_TaoFivePrimes_RHExtendedMomentData256to271
import Definitions.hex_40.hex_66.Def_TaoFivePrimes_RHExtendedMomentCachedNumerator

theorem TaoFivePrimes.rh_moment_256_259_rounding : ∀ n : Fin 4,
    let j := 256+0+n.val
    let c := TaoFivePrimes_RHExtendedMomentData256to271.getD (0+n.val) 0
    c*(RHNextMomentInteger.denominator j:ℤ) ≤ 3*(10^64:ℤ)*RHNextMomentCached.numerator j ∧
    3*(10^64:ℤ)*RHNextMomentCached.numerator j < (c+1)*(RHNextMomentInteger.denominator j:ℤ) := by sorry
