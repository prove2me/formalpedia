-- Prove2me | solution 1 for GlobalTheory.Amp.EntryLaw.measurePreserving_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:34:16.893135+00:00
-- url     : https://prove2.me/submissions/b8119f2d-5c3a-40aa-a7f8-c3697e414580

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw
namespace GlobalTheory.Amp.EntryLaw
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (h : gᴴ * g = 1) :
    MeasurePreserving (fun x : Fin n → ℂ => x ᵥ* g) volume volume := by
  have hdet : LinearMap.det ((Matrix.vecMulLinear g).restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars, ← Matrix.mulVecLin_transpose, ← Matrix.toLin'_apply',
      LinearMap.det_toLin', Matrix.det_transpose, Algebra.norm_complex_apply]
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self] at h1
    exact_mod_cast h1
  refine ⟨(continuous_id.matrix_vecMul continuous_const).measurable, ?_⟩
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℂ))
    (f := (Matrix.vecMulLinear g).restrictScalars ℝ) (by rw [hdet]; exact one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  exact hmap
end GlobalTheory.Amp.EntryLaw
