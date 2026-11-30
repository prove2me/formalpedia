-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpPower_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:05:35.023173+00:00
-- url     : https://prove2.me/submissions/973d6dbc-20e0-4b76-a8e4-b521788dec2f

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_87.hex_d6.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_injective
import Theorems.hex_db.hex_42.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_surjective
import Theorems.hex_6c.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_column_off_index
import Theorems.hex_0b.hex_15.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_column_abs_at_index
import Theorems.hex_8f.hex_71.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_point_eq_sum_coordinateUnit
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p r : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x : Point d) : O3.lpPower r (Q x) = O3.lpPower r x := by
  let σ := signedLpColumnIndex hp Q Qdual hsym
  have hσinj : Function.Injective σ := signedLpColumnIndex_injective hp hsym
  have hQsum : Q x = ∑ i, x i • Q (coordinateUnit i) := by
    have hm := congrArg (signedLpLinearMap Q Qdual hsym) (point_eq_sum_coordinateUnit x)
    simpa [signedLpLinearMap] using hm
  unfold O3.lpPower
  rw [hQsum]
  symm
  apply Finset.sum_bij (fun i _ ↦ σ i)
  · intro i _
    exact Finset.mem_univ _
  · intro i _ j _ hij
    exact hσinj hij
  · intro k _
    obtain ⟨i, hi⟩ := signedLpColumnIndex_surjective hp hsym k
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i _
    have hoff : ∀ j ≠ i, Q (coordinateUnit j) (σ i) = 0 := by
      intro j hji
      apply signedLpSymmetry_column_off_index hp hsym
      intro heq
      exact hji (hσinj heq).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [abs_mul, signedLpSymmetry_column_abs_at_index hp hsym i, mul_one]
    · intro j _ hji
      rw [hoff j hji]
      simp
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
end V7.Stage5AboveTwoLowerS5A2Envelope
