-- Prove2me | solution 1 for GlobalTheory.LevGChar.i_detT_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T23:43:45.949837+00:00
-- url     : https://prove2.me/submissions/93bc9fc6-d9d5-4ce9-87b7-0b3d0b21b04a

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_LevGChar_detT_mul_of
import Theorems.hex_09.hex_de.Thm_P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3
import Theorems.hex_23.hex_97.Thm_GlobalTheory_LevGChar_detT_coe
import Theorems.hex_33.hex_74.Thm_GlobalTheory_LevGChar_detT_res
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
namespace GlobalTheory.LevGChar
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    x * y = 1 → (∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) → NX.InParah v r x → Valued.v (NX.detT r x) = 1 := by
  intro hxy hy hx
  have h1 : resM x hx.1 * resM y hy = 1 := by rw [← resM_mul]; exact resM_one_of _ hxy
  haveI : Invertible (resM x hx.1) := Matrix.invertibleOfIsUnitDet _ (Units.mkOfMulEqOne (resM x hx.1).det (resM y hy).det (by rw [← Matrix.det_mul, h1, Matrix.det_one])).isUnit
  have h2 : NX.detT r (resM x hx.1) * NX.detT r (resM y hy) = 1 := by
    rw [← detT_mul_of (bt_parah hx), h1, detT_one']
  have hne : IsLocalRing.residue ↥(v.adicCompletionIntegers (maximalRealSubfield L)) (NX.detT r (intM x hx.1)) ≠ 0 := by
    rw [detT_res]; exact left_ne_zero_of_mul_eq_one h2
  rw [← detT_coe r x hx.1]
  have hle : Valued.v ((NX.detT r (intM x hx.1) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (NX.detT r (intM x hx.1)).2
  exact le_antisymm hle (not_lt.1 fun h => hne ((res_zero _).2 h))
end GlobalTheory.LevGChar
