-- Prove2me | solution 1 for GlobalTheory.ThKEvKernel.compl_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:10.984173+00:00
-- url     : https://prove2.me/submissions/8d7d81dd-14b6-40a7-a1e4-86648ea926a8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneConstant
import Definitions.hex_e3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionStatement
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairLocalFactorStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_09.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesawStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplit
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_T_exists_orthogonalComplement_embedding_hyperbolicPair
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThKEvKernel
open GlobalTheory.KTowerPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKEvKernel
theorem _root_.solution {n n₁ : ℕ} (hn : n = n₁ + 2) {J : Matrix (Fin n) (Fin n) E} (hJ : ∀ i j, σ (J j i) = J i j)
    (x y : Fin n → E) (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
    (ι : Matrix (Fin n) (Fin n₁) E) (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0)
    (hι : Function.Injective ι.mulVec) (z : Fin n → E) (h1 : form σ J z x = 0) (h2 : form σ J z y = 0) :
    ∃ u, z = ι *ᵥ u := by
  obtain ⟨ι₀, P₀, hP₀, -, hcomp⟩ := GlobalTheory.T.exists_orthogonalComplement_embedding_hyperbolicPair F E σ n n₁ J x y hn hJ hxx hyy hxy
  have key : ∀ u, ι₀ *ᵥ ((P₀ * ι) *ᵥ u) = ι *ᵥ u := fun u => by
    obtain ⟨u', hu'⟩ := hcomp _ (horth u).1 (horth u).2
    rw [← Matrix.mulVec_mulVec, hu', Matrix.mulVec_mulVec u' P₀, hP₀, Matrix.one_mulVec]
  have hinj : Function.Injective (Matrix.mulVecLin (P₀ * ι)) := fun a b hab => hι (by
    have hab' : (P₀ * ι) *ᵥ a = (P₀ * ι) *ᵥ b := hab
    rw [← key, ← key, hab'])
  obtain ⟨u₀, rfl⟩ := hcomp z h1 h2
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj u₀
  exact ⟨u, by rw [← key, ← hu]; rfl⟩
end GlobalTheory.ThKEvKernel
