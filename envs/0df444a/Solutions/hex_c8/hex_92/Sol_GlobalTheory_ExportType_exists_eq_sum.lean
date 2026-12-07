-- Prove2me | solution 1 for GlobalTheory.ExportType.exists_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:49.36737+00:00
-- url     : https://prove2.me/submissions/62eef2fd-c809-4b1e-a052-bc34aabdd4d0

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevel
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF Vc Wc)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
variable {D : D7} {S T : HSp D}
variable {R K A V ι : Type} [CommRing R] [Field K] [Algebra R K] [CommRing A] [Algebra R A] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
variable {Δ : Type}
namespace GlobalTheory.ExportType
theorem _root_.solution (z : V ⊗[R] AddMonoidAlgebra R Δ) :
    ∃ Xi : Δ →₀ V, z = Xi.sum fun δ f => f ⊗ₜ[R] AddMonoidAlgebra.single δ (1 : R) := by
  classical
  have hadd : ∀ X Y : Δ →₀ V, ((X + Y).sum fun δ f => f ⊗ₜ[R] AddMonoidAlgebra.single δ (1 : R)) =
      (X.sum fun δ f => f ⊗ₜ[R] AddMonoidAlgebra.single δ (1 : R)) + Y.sum fun δ f => f ⊗ₜ[R] AddMonoidAlgebra.single δ (1 : R) :=
    fun X Y => Finsupp.sum_add_index' (fun _ => TensorProduct.zero_tmul _ _) fun _ _ _ => TensorProduct.add_tmul _ _ _
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Finsupp.sum_zero_index.symm⟩
  | add y z hy hz =>
    obtain ⟨X, rfl⟩ := hy
    obtain ⟨Y, rfl⟩ := hz
    exact ⟨X + Y, (hadd X Y).symm⟩
  | tmul v w =>
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, Finsupp.sum_zero_index]⟩
    | add w w' hw hw' =>
      obtain ⟨X, hX⟩ := hw
      obtain ⟨Y, hY⟩ := hw'
      exact ⟨X + Y, by rw [TensorProduct.tmul_add, hX, hY, hadd]⟩
    | single δ c =>
      refine ⟨Finsupp.single δ (c • v), ?_⟩
      rw [Finsupp.sum_single_index (by exact TensorProduct.zero_tmul _ _), TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
end GlobalTheory.ExportType
