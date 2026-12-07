-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.height_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:36.182419+00:00
-- url     : https://prove2.me/submissions/0a30951a-bece-4c41-9c6d-567f408a6d6d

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
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (A c2 σ : ℝ) (hA : 0 < A) (hc : 0 < c2) :
    (A ^ 2 / c2 ^ 2) ^ (1 / 2 - σ) = A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1) := by
  have e : ∀ x : ℝ, 0 < x → (x ^ 2) ^ (1 / 2 - σ) = x ^ (1 - 2 * σ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow (by positivity) (by positivity), e A hA, e c2 hc, div_eq_mul_inv,
    ← Real.rpow_neg hc.le]
  congr 2
  ring
end GlobalTheory.CompanionTheory.PrimalIntC
