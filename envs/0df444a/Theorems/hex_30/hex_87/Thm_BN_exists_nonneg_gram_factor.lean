-- Prove2me | Theorems.hex_30.hex_87.Thm_BN_exists_nonneg_gram_factor
-- name    : BN.exists_nonneg_gram_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:58:44.102476+00:00
-- url     : https://prove2.me/theorems/3087178b-4621-4f14-9617-751343492c2d
-- title:
--   BN: exists nonneg gram factor
-- statement:
--   The BN construction uses the exists nonneg gram factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L165-L236
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L165-L236

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.exists_nonneg_gram_factor (z : n → Fin 2 → ℝ)
    (hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j) :
    ∃ p q : n → ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      gram z = vecMulVec p p + vecMulVec q q := by sorry
