-- Prove2me | solution 1 for BookProof.QuantizationWeyl.weyl
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T10:42:32.450928+00:00
-- url     : https://prove2.me/submissions/423bcf8f-9793-42d7-9c49-e861e0c74dc4

-- Generated from ChapterQuantizationWeyl.lean — solution of BookProof.QuantizationWeyl.weyl
import Mathlib
import Definitions.hex_0d.hex_d1.Def_ChapterQuantizationWeyl
import Theorems.hex_24.hex_a0.Thm_BookProof_QuantizationWeyl_Heis_mul
import Theorems.hex_84.hex_9e.Thm_BookProof_QuantizationWeyl_exp_Ngen
import Theorems.hex_ca.hex_07.Thm_BookProof_QuantizationWeyl_smul_Xgen
import Theorems.hex_d6.hex_ba.Thm_BookProof_QuantizationWeyl_smul_Ygen
import Theorems.hex_30.hex_88.Thm_BookProof_QuantizationWeyl_sum_XYZ
open BookProof.QuantizationWeyl



open NormedSpace
open scoped Matrix


attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option maxHeartbeats 1000000 in
theorem solution (a b : ℝ) :
    NormedSpace.exp (a • Xgen) * NormedSpace.exp (b • Ygen)
      = NormedSpace.exp (a • Xgen + b • Ygen + (a * b / 2) • Zgen) := by

  rw [sum_XYZ, smul_Xgen, smul_Ygen, exp_Ngen, exp_Ngen, exp_Ngen, Heis_mul]
  norm_num
