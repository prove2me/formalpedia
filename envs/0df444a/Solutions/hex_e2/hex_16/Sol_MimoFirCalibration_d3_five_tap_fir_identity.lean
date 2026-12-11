-- Prove2me | solution 1 for MimoFirCalibration.d3_five_tap_fir_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:59:44.809883+00:00
-- url     : https://prove2.me/submissions/9ce1a4f8-80d2-4317-8627-84271f08fdd0

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_b8.hex_7b.Thm_MimoFirCalibration_evalQPoly_congr_of_qPolyEq
import Theorems.hex_fa.hex_ae.Thm_MimoFirCalibration_qPolyEq_of_qPolyEqb

open MimoFirCalibration

theorem solution :
    ∀ y : Q,
      let P_cos := mat3ComposeLinear (qMk 5 4) (qMk 9 4) (mat3QuadPoly C0_d3 C1_d3 C2_d3)
      qEq (evalQPoly (firEntryPoly B0_d3.1.1 B1_d3.1.1 B2_d3.1.1) y) (evalQPoly P_cos.1.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.1.2.1 B1_d3.1.2.1 B2_d3.1.2.1) y) (evalQPoly P_cos.1.2.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.1.2.2 B1_d3.1.2.2 B2_d3.1.2.2) y) (evalQPoly P_cos.1.2.2 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.1.2.1 B1_d3.2.1.2.1 B2_d3.2.1.2.1) y) (evalQPoly P_cos.2.1.2.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.1.2.2 B1_d3.2.1.2.2 B2_d3.2.1.2.2) y) (evalQPoly P_cos.2.1.2.2 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.2.2.2 B1_d3.2.2.2.2 B2_d3.2.2.2.2) y) (evalQPoly P_cos.2.2.2.2 y) := by
  intro y
  exact ⟨evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y⟩
