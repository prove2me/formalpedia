-- Prove2me | solution 1 for GlobalTheory.ArchNorm.cls_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:34:56.119297+00:00
-- url     : https://prove2.me/submissions/59e91a21-13a6-4b2a-9833-56861f6b8bc1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Theorems.hex_12.hex_70.Thm_GlobalTheory_ArchNorm_pow_le_exp
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_ArchNorm_mul_le_exp
import Theorems.hex_58.hex_e9.Thm_GlobalTheory_ArchNorm_le_exp_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchNorm
namespace GlobalTheory.ArchNorm
theorem _root_.solution (f k : ℕ) (n r l L : ℝ) (hf : 1 ≤ f) (hk : (k : ℝ) ≤ 2 * n) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (h1 : (f : ℝ) * (2 * n) ≤ Real.exp l) (h2 : r ≤ Real.exp L) :
    (12 * (f : ℝ) ^ 2 * (k : ℝ) ^ 4 * r ^ 2) ^ (6 * f * k ^ 2) ≤
      Real.exp (24 * f * n ^ 2 * (12 + 4 * l + 2 * L)) := by
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine pow_le_exp (by positivity) (by positivity) ?_ ?_
  · have e1 : (f : ℝ) ^ 2 * (k : ℝ) ^ 4 ≤ Real.exp (4 * l) := by
      refine le_trans ?_ (pow_le_exp (y := (f : ℝ) * (2 * n)) (n := 4) (by nlinarith) hl h1 (by norm_num))
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ hf' (by norm_num)) (pow_le_pow_left₀ hk0 hk 4) (by positivity)
        (by positivity)
    have e2 : r ^ 2 ≤ Real.exp (2 * L) := pow_le_exp hr hL h2 (by norm_num)
    rw [mul_assoc (12 : ℝ)]
    exact mul_le_exp (by positivity) (mul_le_exp (by positivity) (le_exp_self 12) e1) e2
  · push_cast
    have := pow_le_pow_left₀ hk0 hk 2
    nlinarith
end GlobalTheory.ArchNorm
