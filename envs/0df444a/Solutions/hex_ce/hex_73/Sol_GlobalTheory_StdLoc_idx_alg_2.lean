-- Prove2me | solution 2 for GlobalTheory.StdLoc.idx_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:22:14.565291+00:00
-- url     : https://prove2.me/submissions/061f1243-ea61-43e0-9e58-e0d7c4ebb993

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdealStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdealStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactorsStatement
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBlockParabolicSubgroupGLStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.StdLoc
theorem solution (q : ℝ) (hq : q ≠ 0) (c a a' : ℕ) :
    q ^ (c * (a + a') ^ 2) * glVol q (a + a') /
      (q ^ (c * a ^ 2) * glVol q a * (q ^ (c * a' ^ 2) * glVol q a') * (q ^ c) ^ (a * a')) = blockIdx q c a a' := by
  unfold GlobalTheory.StdLoc.blockIdx
  have hX : q ^ (c * (a + a') ^ 2) =
      q ^ (c * a ^ 2) * q ^ (c * a' ^ 2) * (q ^ c) ^ (a * a') * q ^ (c * a * a') := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have hA : q ^ (c * a ^ 2) * q ^ (c * a' ^ 2) * (q ^ c) ^ (a * a') ≠ 0 := by
    have := pow_ne_zero (c * a ^ 2) hq
    have := pow_ne_zero (c * a' ^ 2) hq
    have := pow_ne_zero (a * a') (pow_ne_zero c hq)
    positivity
  rw [hX]
  calc q ^ (c * a ^ 2) * q ^ (c * a' ^ 2) * (q ^ c) ^ (a * a') * q ^ (c * a * a') *
        GlobalTheory.StdLoc.glVol q (a + a') /
        (q ^ (c * a ^ 2) * GlobalTheory.StdLoc.glVol q a *
          (q ^ (c * a' ^ 2) * GlobalTheory.StdLoc.glVol q a') * (q ^ c) ^ (a * a'))
      = (q ^ (c * a ^ 2) * q ^ (c * a' ^ 2) * (q ^ c) ^ (a * a')) *
          (q ^ (c * a * a') * GlobalTheory.StdLoc.glVol q (a + a')) /
        ((q ^ (c * a ^ 2) * q ^ (c * a' ^ 2) * (q ^ c) ^ (a * a')) *
          (GlobalTheory.StdLoc.glVol q a * GlobalTheory.StdLoc.glVol q a')) := by ring
    _ = _ := mul_div_mul_left _ _ hA
