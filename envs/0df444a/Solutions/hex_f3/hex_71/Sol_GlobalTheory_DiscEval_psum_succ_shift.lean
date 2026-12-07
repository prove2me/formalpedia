-- Prove2me | solution 1 for GlobalTheory.DiscEval.psum_succ_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:36.427685+00:00
-- url     : https://prove2.me/submissions/09ccfe52-5164-4ce7-b58a-631c6d27115a

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable {p : ℕ} {A K C B : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B]
  {i : C →+* B} {κ : K →+* B} {a : A →+* K}
namespace GlobalTheory.DiscEval
theorem _root_.solution (L : PowerSeries K) (x : B) (n : ℕ) :
    psum κ L x (n + 1) = κ (coeff 0 L) + x * psum κ (PowerSeries.mk fun k => coeff (k + 1) L) x n := by
  have e : ∀ k ∈ range n, κ (coeff (k + 1) L) * x ^ (k + 1) =
      x * (κ (coeff k (PowerSeries.mk fun k => coeff (k + 1) L)) * x ^ k) := fun k _ => by
    rw [coeff_mk, pow_succ]
    ring
  rw [psum, psum, sum_range_succ', sum_congr rfl e, ← Finset.mul_sum, pow_zero, mul_one, add_comm]
end GlobalTheory.DiscEval
