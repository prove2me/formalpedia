-- Prove2me | solution 1 for SoberonConvexBody.Tensors.zero_has_unique_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:32.820974+00:00
-- url     : https://prove2.me/submissions/df095fa8-6d80-446f-9af9-e49f0776e9b2

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_eb.hex_66.Thm_SoberonConvexBody_Tensors_mForm_comm
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_c2.hex_a9.Thm_SoberonConvexBody_Tensors_IsONFrame_first_row_sq_sum
import Theorems.hex_02.hex_a0.Thm_SoberonConvexBody_Tensors_no_inactive_diagonal_column
import Theorems.hex_03.hex_4e.Thm_SoberonConvexBody_Tensors_cubic_unperturbed_zero
import Theorems.hex_eb.hex_9b.Thm_SoberonConvexBody_Tensors_quartic_zero_of_obstruction_zero
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_d5.hex_24.Thm_SoberonConvexBody_Tensors_inactive_column_of_three_active
import Theorems.hex_d2.hex_19.Thm_SoberonConvexBody_Tensors_inactive_column_of_two_active
import Theorems.hex_3a.hex_ea.Thm_SoberonConvexBody_Tensors_obstruction_zero_ne_of_all_first_coordinates_ne_zero
import Theorems.hex_2b.hex_19.Thm_SoberonConvexBody_Tensors_three_mul_B
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    ∃ j : Fin 4, q j 0 ≠ 0 ∧ forall i, i ≠ j -> q i 0 = 0 := by
  by_cases h0 : q 0 0 = 0
  · by_cases h1 : q 1 0 = 0
    · by_cases h2 : q 2 0 = 0
      · by_cases h3 : q 3 0 = 0
        · have h := hq.first_row_sq_sum
          simp_all
        · refine ⟨3, h3, ?_⟩
          intro i hi
          fin_cases i <;> simp_all
      · by_cases h3 : q 3 0 = 0
        · refine ⟨2, h2, ?_⟩
          intro i hi
          fin_cases i <;> simp_all
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 2 0 1 (by decide) (by decide) (by decide)
          simp only [h0, h1, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 2 3 0 (by decide) (by decide) (by decide)
          simp only [h0, h1, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 2 3 1 (by decide) (by decide) (by decide)
          simp only [h0, h1, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 2 3 0 1
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 2) (q 3) (q 0) (q 1)
          rw [eB] at eB3
          simp only [nForm, h0, h1, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 2 0) (q 3 0)
            (mForm (q 2) (q 3)) (mForm (q 2) (q 0)) (mForm (q 2) (q 1))
            (mForm (q 3) (q 0)) (mForm (q 3) (q 1)) (mForm (q 0) (q 1))
            h2 h3 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 0 h0
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 1 h1
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
    · by_cases h2 : q 2 0 = 0
      · by_cases h3 : q 3 0 = 0
        · refine ⟨1, h1, ?_⟩
          intro i hi
          fin_cases i <;> simp_all
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 1 0 2 (by decide) (by decide) (by decide)
          simp only [h0, h2, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 1 3 0 (by decide) (by decide) (by decide)
          simp only [h0, h2, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 1 3 2 (by decide) (by decide) (by decide)
          simp only [h0, h2, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 1 3 0 2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 1) (q 3) (q 0) (q 2)
          rw [eB] at eB3
          simp only [nForm, h0, h2, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 1 0) (q 3 0)
            (mForm (q 1) (q 3)) (mForm (q 1) (q 0)) (mForm (q 1) (q 2))
            (mForm (q 3) (q 0)) (mForm (q 3) (q 2)) (mForm (q 0) (q 2))
            h1 h3 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 0 h0
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 2 h2
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
      · by_cases h3 : q 3 0 = 0
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 1 0 3 (by decide) (by decide) (by decide)
          simp only [h0, h3, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 1 2 0 (by decide) (by decide) (by decide)
          simp only [h0, h3, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 1 2 3 (by decide) (by decide) (by decide)
          simp only [h0, h3, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 1 2 0 3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 1) (q 2) (q 0) (q 3)
          rw [eB] at eB3
          simp only [nForm, h0, h3, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 1 0) (q 2 0)
            (mForm (q 1) (q 2)) (mForm (q 1) (q 0)) (mForm (q 1) (q 3))
            (mForm (q 2) (q 0)) (mForm (q 2) (q 3)) (mForm (q 0) (q 3))
            h1 h2 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 0 h0
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 3 h3
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
        · exfalso
          have e1 := cubic_unperturbed_zero q hz 1 2 0 (by decide) (by decide) (by decide)
          simp only [h0, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 1 3 0 (by decide) (by decide) (by decide)
          simp only [h0, zero_mul, add_zero] at e2
          have e3 := cubic_unperturbed_zero q hz 2 3 0 (by decide) (by decide) (by decide)
          simp only [h0, zero_mul, add_zero] at e3
          obtain ⟨z1, z2, z3⟩ := inactive_column_of_three_active
            (q 1 0) (q 2 0) (q 3 0) (mForm (q 1) (q 0)) (mForm (q 2) (q 0)) (mForm (q 3) (q 0))
            h1 h2 h3 e1 e2 e3
          apply no_inactive_diagonal_column q hq 0 h0
          intro i hi
          fin_cases i <;> simp_all
  · by_cases h1 : q 1 0 = 0
    · by_cases h2 : q 2 0 = 0
      · by_cases h3 : q 3 0 = 0
        · refine ⟨0, h0, ?_⟩
          intro i hi
          fin_cases i <;> simp_all
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 0 1 2 (by decide) (by decide) (by decide)
          simp only [h1, h2, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 0 3 1 (by decide) (by decide) (by decide)
          simp only [h1, h2, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 3 2 (by decide) (by decide) (by decide)
          simp only [h1, h2, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 0 3 1 2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 0) (q 3) (q 1) (q 2)
          rw [eB] at eB3
          simp only [nForm, h1, h2, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 0 0) (q 3 0)
            (mForm (q 0) (q 3)) (mForm (q 0) (q 1)) (mForm (q 0) (q 2))
            (mForm (q 3) (q 1)) (mForm (q 3) (q 2)) (mForm (q 1) (q 2))
            h0 h3 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 1 h1
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 2 h2
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
      · by_cases h3 : q 3 0 = 0
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 0 1 3 (by decide) (by decide) (by decide)
          simp only [h1, h3, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 0 2 1 (by decide) (by decide) (by decide)
          simp only [h1, h3, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 2 3 (by decide) (by decide) (by decide)
          simp only [h1, h3, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 0 2 1 3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 0) (q 2) (q 1) (q 3)
          rw [eB] at eB3
          simp only [nForm, h1, h3, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 0 0) (q 2 0)
            (mForm (q 0) (q 2)) (mForm (q 0) (q 1)) (mForm (q 0) (q 3))
            (mForm (q 2) (q 1)) (mForm (q 2) (q 3)) (mForm (q 1) (q 3))
            h0 h2 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 1 h1
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 3 h3
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
        · exfalso
          have e1 := cubic_unperturbed_zero q hz 0 2 1 (by decide) (by decide) (by decide)
          simp only [h1, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 3 1 (by decide) (by decide) (by decide)
          simp only [h1, zero_mul, add_zero] at e2
          have e3 := cubic_unperturbed_zero q hz 2 3 1 (by decide) (by decide) (by decide)
          simp only [h1, zero_mul, add_zero] at e3
          obtain ⟨z0, z2, z3⟩ := inactive_column_of_three_active
            (q 0 0) (q 2 0) (q 3 0) (mForm (q 0) (q 1)) (mForm (q 2) (q 1)) (mForm (q 3) (q 1))
            h0 h2 h3 e1 e2 e3
          apply no_inactive_diagonal_column q hq 1 h1
          intro i hi
          fin_cases i <;> simp_all
    · by_cases h2 : q 2 0 = 0
      · by_cases h3 : q 3 0 = 0
        · exfalso
          have e0 := cubic_unperturbed_zero q hz 0 2 3 (by decide) (by decide) (by decide)
          simp only [h2, h3, zero_mul, add_zero] at e0
          have e1 := cubic_unperturbed_zero q hz 0 1 2 (by decide) (by decide) (by decide)
          simp only [h2, h3, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 1 3 (by decide) (by decide) (by decide)
          simp only [h2, h3, zero_mul, add_zero] at e2
          have eB := quartic_zero_of_obstruction_zero 0 q hz 0 1 2 3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have eB3 := three_mul_B (q 0) (q 1) (q 2) (q 3)
          rw [eB] at eB3
          simp only [nForm, h2, h3, mul_zero, zero_mul, add_zero] at eB3
          rcases inactive_column_of_two_active (q 0 0) (q 1 0)
            (mForm (q 0) (q 1)) (mForm (q 0) (q 2)) (mForm (q 0) (q 3))
            (mForm (q 1) (q 2)) (mForm (q 1) (q 3)) (mForm (q 2) (q 3))
            h0 h1 e0 e1 e2 eB3.symm with h | h
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 2 h2
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
          · obtain ⟨ha, hb, hjk⟩ := h
            apply no_inactive_diagonal_column q hq 3 h3
            intro i hi
            fin_cases i <;> first | contradiction | exact ha | exact hb | exact hjk | (rw [mForm_comm]; first | exact ha | exact hb | exact hjk)
        · exfalso
          have e1 := cubic_unperturbed_zero q hz 0 1 2 (by decide) (by decide) (by decide)
          simp only [h2, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 3 2 (by decide) (by decide) (by decide)
          simp only [h2, zero_mul, add_zero] at e2
          have e3 := cubic_unperturbed_zero q hz 1 3 2 (by decide) (by decide) (by decide)
          simp only [h2, zero_mul, add_zero] at e3
          obtain ⟨z0, z1, z3⟩ := inactive_column_of_three_active
            (q 0 0) (q 1 0) (q 3 0) (mForm (q 0) (q 2)) (mForm (q 1) (q 2)) (mForm (q 3) (q 2))
            h0 h1 h3 e1 e2 e3
          apply no_inactive_diagonal_column q hq 2 h2
          intro i hi
          fin_cases i <;> simp_all
      · by_cases h3 : q 3 0 = 0
        · exfalso
          have e1 := cubic_unperturbed_zero q hz 0 1 3 (by decide) (by decide) (by decide)
          simp only [h3, zero_mul, add_zero] at e1
          have e2 := cubic_unperturbed_zero q hz 0 2 3 (by decide) (by decide) (by decide)
          simp only [h3, zero_mul, add_zero] at e2
          have e3 := cubic_unperturbed_zero q hz 1 2 3 (by decide) (by decide) (by decide)
          simp only [h3, zero_mul, add_zero] at e3
          obtain ⟨z0, z1, z2⟩ := inactive_column_of_three_active
            (q 0 0) (q 1 0) (q 2 0) (mForm (q 0) (q 3)) (mForm (q 1) (q 3)) (mForm (q 2) (q 3))
            h0 h1 h2 e1 e2 e3
          apply no_inactive_diagonal_column q hq 3 h3
          intro i hi
          fin_cases i <;> simp_all
        · exfalso
          exact obstruction_zero_ne_of_all_first_coordinates_ne_zero q
            (by intro i; fin_cases i <;> assumption) hz
end SoberonConvexBody.Tensors
