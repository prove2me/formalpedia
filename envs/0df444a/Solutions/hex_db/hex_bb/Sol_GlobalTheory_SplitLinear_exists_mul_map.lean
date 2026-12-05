-- Prove2me | solution 1 for GlobalTheory.SplitLinear.exists_mul_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:17.512195+00:00
-- url     : https://prove2.me/submissions/db06bbfc-a98a-405b-93a5-b1915faaa2ed

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_SplitLinear_det_mulR
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_SplitLinear_mulR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
variable {K : Type} [Field K] {a b : ℕ}
theorem solution (H : Matrix (Fin b) (Fin b) K) (G : Matrix (Fin a) (Fin a) K) :
    ∃ B : Matrix (Fin b) (Fin a) K →ₗ[K] Matrix (Fin b) (Fin a) K, (∀ w, B w = H * w * G) ∧
      LinearMap.det B = G.det ^ b * H.det ^ a := by
  let L := (Matrix.transposeLinearEquiv (Fin b) (Fin a) K K).symm
  refine ⟨((L : Matrix (Fin a) (Fin b) K →ₗ[K] Matrix (Fin b) (Fin a) K) ∘ₗ mulR a Hᵀ ∘ₗ
      (L.symm : Matrix (Fin b) (Fin a) K →ₗ[K] Matrix (Fin a) (Fin b) K)) ∘ₗ mulR b G, fun w => ?_, ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, mulR_apply, LinearEquiv.coe_coe, L,
      LinearEquiv.symm_symm, Matrix.transposeLinearEquiv_apply, Matrix.mul_assoc]
    change ((w * G)ᵀ * Hᵀ)ᵀ = H * (w * G)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  · rw [LinearMap.det_comp, LinearMap.det_conj, det_mulR, det_mulR, Matrix.det_transpose, mul_comm]
