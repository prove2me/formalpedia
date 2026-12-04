-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Twist.integral_comp_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:11:59.838523+00:00
-- url     : https://prove2.me/submissions/579feadc-b255-4534-b29d-928d97708981

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
import Theorems.hex_5c.hex_07.Thm_GroundTheory_Automorphic_GJGlobal_Twist_coe_invMod
import Theorems.hex_a8.hex_40.Thm_GroundTheory_Automorphic_GJGlobal_Twist_map_mul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist
namespace GroundTheory.Automorphic.GJGlobal.Twist
theorem _root_.solution (a b : GL (Fin n) 𝔸[K]) (f : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) :
    ∫ x, f ((a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K]))
        ∂adelicMatrixMeasure K n =
      ((((detModule K n a : ℝ) * (detModule K n b : ℝ)) ^ n)⁻¹ : ℂ) *
        ∫ x, f x ∂adelicMatrixMeasure K n := by
  have hemb : MeasurableEmbedding (mulMulHomeomorph a b) :=
    (mulMulHomeomorph a b).toMeasurableEquiv.measurableEmbedding
  have h1 := hemb.integral_map (μ := adelicMatrixMeasure K n) f
  change ∫ x, f (mulMulHomeomorph a b x) ∂adelicMatrixMeasure K n = _
  rw [← h1]
  change ∫ y, f y ∂(adelicMatrixMeasure K n).map
    (fun x => (a : Matrix (Fin n) (Fin n) 𝔸[K]) * x * (b : Matrix (Fin n) (Fin n) 𝔸[K])) = _
  rw [map_mul_mul, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  congr 1
  push_cast
  rw [coe_invMod, coe_invMod]
  push_cast
  rw [← mul_inv, inv_pow]
end GroundTheory.Automorphic.GJGlobal.Twist
