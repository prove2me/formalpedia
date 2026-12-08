-- Prove2me | solution 1 for GlobalTheory.Unf.MajInt.real_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:03:02.725592+00:00
-- url     : https://prove2.me/submissions/54cc4ae2-f969-4952-9b17-f1c65a5aa6b2

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixSchwartzMajorantMeasurableRationalShStatement
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_85.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableMajorantCoordinateCosetMeasure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.MajInt
namespace GlobalTheory.Unf.MajInt
theorem _root_.solution (d R : ℕ) :
    (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹) * ((((2 * (R + 1) + 1) ^ 2) ^ d : ℕ) : ℝ) ≤ 9 ^ d * ((((R : ℝ) + 1) ^ 2)⁻¹) := by
  set s : ℝ := (R : ℝ) + 1 with hs
  have hs1 : 1 ≤ s := by rw [hs]; have : (0 : ℝ) ≤ R := Nat.cast_nonneg R; linarith
  have hs0 : 0 < s := by linarith
  have e1 : (1 + (R : ℝ)) = s := by rw [hs]; ring
  rw [e1]
  push_cast
  rw [← hs]
  have h1 : ((2 * s + 1) ^ 2) ^ d ≤ 9 ^ d * s ^ (2 * d) := by
    calc ((2 * s + 1) ^ 2) ^ d ≤ ((3 * s) ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2) d
      _ = 9 ^ d * s ^ (2 * d) := by rw [pow_mul, ← mul_pow]; ring
  rw [inv_mul_le_iff₀ (by positivity)]
  have e2 : s ^ (2 * d + 2) * (9 ^ d * (s ^ 2)⁻¹) = 9 ^ d * s ^ (2 * d) := by
    rw [pow_add]; field_simp
  rw [e2]; exact h1
end GlobalTheory.Unf.MajInt
