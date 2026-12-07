-- Prove2me | solution 1 for GlobalTheory.LTPer.sum_sub_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:38:57.927679+00:00
-- url     : https://prove2.me/submissions/f8f83553-d2b8-4a62-8203-09d3dd96f4d0

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansionStatement
import Definitions.hex_8c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernelStatement
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZeroStatement
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.LTPer
namespace GlobalTheory.LTPer
theorem _root_.solution {A : Type*} [CommRing A] (I : Ideal A) {x : A} (hx : x ∈ I) (c : ℕ → A) (N : ℕ)
    (hc : ∀ j, N ≤ j → c j = 0) (n : ℕ) :
    ∑ j ∈ Finset.range N, c j * x ^ j - ∑ j ∈ Finset.range n, c j * x ^ j ∈ I ^ n := by
  rcases le_or_gt n N with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.1 hj).1 (Ideal.pow_mem_pow hx j)
  · rw [← Finset.sum_range_add_sum_Ico _ h.le, sub_add_cancel_left,
      Finset.sum_eq_zero (fun j hj => by rw [hc j (Finset.mem_Ico.1 hj).1, zero_mul]), neg_zero]
    exact Ideal.zero_mem _
end GlobalTheory.LTPer
