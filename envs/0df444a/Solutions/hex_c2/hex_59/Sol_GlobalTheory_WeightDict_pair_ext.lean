-- Prove2me | solution 1 for GlobalTheory.WeightDict.pair_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:08.967638+00:00
-- url     : https://prove2.me/submissions/0e95c099-c1be-41ae-9c02-81aed7fca44f

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_c3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryAutFormEqZeroOfFinitePoints
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDictionaryCmFieldAutomorphic
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroup
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_2c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHighestWeightVectorDualWeylModuleUpperStatement
import Definitions.hex_bf.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylModuleIntertwinesGLOfUnitaryGroupStatement
import Definitions.hex_e2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightAgreesUnderModularFormDictionary
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4c.hex_ec.Thm_GlobalTheory_WeightRealExt_continuous_polyMat
import Theorems.hex_a0.hex_90.Thm_GlobalTheory_WeightRealExt_dense_rat_fin
import Theorems.hex_7d.hex_05.Thm_GlobalTheory_WeightRealExt_exists_unitaryRationalMatrix_of_mem_definiteUnitaryRational
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_WeightRealExt_polyMat_congr
import Theorems.hex_64.hex_54.Thm_GlobalTheory_WeightRealExt_polyMat_rat
import Theorems.hex_a5.hex_c1.Thm_GlobalTheory_WeylGL_flip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Matrix Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.WeightDict
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.WeightDict
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GQ L n) W} (a : NG.AlgWt L n)
    (R : UA L n →* Module.End ℂ W) (hfin : ∀ k ∈ finU L n, R k = 1)
    (hrat : ∀ (γ : UA L n) (γQ : GQ L n) (γ₀ : GL (Fin n) L), γ.1 = ratGL L n γ₀ →
      (((γQ : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
        (γ₀ : Matrix (Fin n) (Fin n) L).map Algebra.TensorProduct.includeLeftRingHom → R γ = ρ γQ)
    (hcont : ∀ (v : W) (μ : Module.Dual ℂ W), Continuous fun g : UA L n => μ (R g v))
    (B : W →ₗ[ℂ] a.W →ₗ[ℂ] ℂ) (hB : ∀ γ x y, B (ρ γ x) (a.ρ γ y) = B x y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ a.W)
    (P : ι → ι → MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ) (hP : GlobalTheory.AlgWtHW.Agrees a b P)
    (w : W) (c : ι → ℂ) (g : UA L n) :
    B (R g⁻¹ w) (b.equivFun.symm c) = B w (b.equivFun.symm (GlobalTheory.WeightRealExt.polyMat P g *ᵥ c)) := by
  have h1 : Continuous fun g : UA L n => B (R g⁻¹ w) (b.equivFun.symm c) :=
    (hcont w (B.flip (b.equivFun.symm c))).comp continuous_inv
  have h2 : Continuous fun g : UA L n => B w (b.equivFun.symm (GlobalTheory.WeightRealExt.polyMat P g *ᵥ c)) :=
    (LinearMap.continuous_of_finiteDimensional (B w ∘ₗ b.equivFun.symm.toLinearMap)).comp
      ((GlobalTheory.WeightRealExt.continuous_polyMat P).matrix_mulVec continuous_const)
  refine congrFun (Continuous.ext_on GlobalTheory.WeightRealExt.dense_rat_fin h1 h2 fun z hz => ?_) g
  obtain ⟨γ, hγ, k, hk, rfl⟩ := Set.mem_mul.1 hz
  obtain ⟨γ₀, hγ₀⟩ := GlobalTheory.WeightRealExt.exists_unitaryRationalMatrix_of_mem_definiteUnitaryRational hγ
  have hR : R γ = ρ (GlobalTheory.WeightRealExt.ratPt γ₀) := hrat γ _ γ₀.1 hγ₀ rfl
  have hM : GlobalTheory.WeightRealExt.polyMat P (γ * k) = LinearMap.toMatrix b b (a.ρ (GlobalTheory.WeightRealExt.ratPt γ₀)) := by
    have hk' : cInf k = 1 := hk
    rw [GlobalTheory.WeightRealExt.polyMat_congr P (g := γ * k) (h := γ) (by rw [map_mul, hk', mul_one]),
      GlobalTheory.WeightRealExt.polyMat_rat P γ γ₀.1 hγ₀]
    exact (hP _ γ₀.1 rfl).symm
  have e1 : b.equivFun.symm (GlobalTheory.WeightRealExt.polyMat P (γ * k) *ᵥ c) =
      a.ρ (GlobalTheory.WeightRealExt.ratPt γ₀) (b.equivFun.symm c) := by
    rw [hM, LinearEquiv.symm_apply_eq]
    have := LinearMap.toMatrix_mulVec_repr b b (a.ρ (GlobalTheory.WeightRealExt.ratPt γ₀)) (b.equivFun.symm c)
    rw [← b.equivFun_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
    exact this
  have e2 : ρ (GlobalTheory.WeightRealExt.ratPt γ₀) (R (γ * k)⁻¹ w) = w := by
    rw [_root_.mul_inv_rev, map_mul, hfin _ ((finU L n).inv_mem hk), one_mul, ← hR, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  change B (R (γ * k)⁻¹ w) _ = B w _
  rw [e1, ← hB (GlobalTheory.WeightRealExt.ratPt γ₀), e2]
end GlobalTheory.WeightDict
