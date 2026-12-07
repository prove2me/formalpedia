-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PrimalIntC.height_power
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:26:57.156826+00:00
-- url     : https://prove2.me/submissions/95dab11a-4b7b-4487-80a8-f5eac1ba5cd2

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
theorem solution (A c2 σ : ℝ) (hA : 0 < A) (hc : 0 < c2) :
    (A ^ 2 / c2 ^ 2) ^ (1 / 2 - σ) = A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1) := by
  rw [Real.div_rpow (sq_nonneg A) (sq_nonneg c2),
    ← Real.rpow_natCast A 2, ← Real.rpow_natCast c2 2,
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hc.le,
    div_eq_mul_inv, ← Real.rpow_neg hc.le]
  congr 1 <;> congr 1 <;> push_cast <;> ring
