-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_shiftVec
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:20.04964+00:00
-- url     : https://prove2.me/submissions/1351d358-49e6-4b5e-850e-1da752114b74

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] (K : Fin (n + 1) → ℝ) (j : Nat) :
    knotAt (shiftVec K) j = knotAt K (j + 1) := by
  unfold knotAt shiftVec
  by_cases hj : j < n
  · rw [dif_pos hj, dif_pos (by omega : j + 1 < n + 1)]
  · rw [dif_neg hj, dif_neg (by omega : ¬ j + 1 < n + 1)]
    have hn : n ≠ 0 := NeZero.ne n
    congr 1
    ext
    dsimp
    omega
