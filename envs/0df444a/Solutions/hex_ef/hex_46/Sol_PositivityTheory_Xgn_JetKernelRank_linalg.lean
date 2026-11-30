-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.linalg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:31:12.865819+00:00
-- url     : https://prove2.me/submissions/453b56cf-8d7f-47a9-8d56-0e3c498bbf0a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open TensorProduct TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {B : Type} [CommRing B] [Algebra k B]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution {d : ℕ} (M N P : Matrix (Fin d) (Fin d) k)
    (T : ((Fin d → k) × (Fin d → k)) →ₗ[k] ((Fin d → k) × (Fin d → k)))
    (hT : ∀ y, T y = (M.mulVec y.1, N.transpose.mulVec y.2 - P.transpose.mulVec y.1)) :
    ∃ (r s : ℕ) (u : Fin s → Fin d → k) (v : Fin r → Fin d → k), LinearIndependent k u ∧ LinearIndependent k v ∧
      (∀ j, M.mulVec (u j) = 0) ∧ (∀ i, N.mulVec (v i) = 0) ∧ (∀ i j, u j ⬝ᵥ P.mulVec (v i) = 0) ∧
      Module.finrank k (LinearMap.ker T) ≤ r + s := by
  let π := (LinearMap.fst k _ _).domRestrict (LinearMap.ker T)
  let U := LinearMap.range π
  let V := LinearMap.ker N.mulVecLin
  have hU : ∀ u ∈ U, ∃ φ, M.mulVec u = 0 ∧ N.transpose.mulVec φ = P.transpose.mulVec u := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    rw [LinearMap.mem_ker, hT, Prod.mk_eq_zero, sub_eq_zero] at hy
    exact ⟨y.2, hy⟩
  refine ⟨_, _, fun j => (Module.finBasis k U j).1, fun i => (Module.finBasis k V i).1,
    (Module.finBasis k U).linearIndependent.map' U.subtype (Submodule.ker_subtype _),
    (Module.finBasis k V).linearIndependent.map' V.subtype (Submodule.ker_subtype _),
    fun j => (hU _ (Module.finBasis k U j).2).choose_spec.1, fun i => (Module.finBasis k V i).2, fun i j => ?_, ?_⟩
  · obtain ⟨φ, -, h⟩ := hU _ (Module.finBasis k U j).2
    have hv : N.mulVec (Module.finBasis k V i).1 = 0 := (Module.finBasis k V i).2
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← h, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · have a1 := π.finrank_range_add_finrank_ker
    have a2 := N.mulVecLin.finrank_range_add_finrank_ker
    have a3 := N.transpose.mulVecLin.finrank_range_add_finrank_ker
    have a4 : Module.finrank k (LinearMap.range N.transpose.mulVecLin) =
      Module.finrank k (LinearMap.range N.mulVecLin) := Matrix.rank_transpose N
    have key : ∀ y : LinearMap.ker π, y.1.1.1 = 0 ∧ N.transpose.mulVec y.1.1.2 = 0 := fun y => by
      have h1 : y.1.1.1 = 0 := y.2
      have h2 := y.1.2
      rw [LinearMap.mem_ker, hT, Prod.mk_eq_zero, h1, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at h2
      exact ⟨h1, h2.2⟩
    have a5 : Module.finrank k (LinearMap.ker π) ≤ Module.finrank k (LinearMap.ker N.transpose.mulVecLin) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (LinearMap.snd k _ _ ∘ₗ (LinearMap.ker T).subtype ∘ₗ (LinearMap.ker π).subtype).codRestrict _
          fun y => (key y).2) fun a b e => Subtype.ext (Subtype.ext (Prod.ext ((key a).1.trans (key b).1.symm)
            (congrArg Subtype.val e)))
    change _ ≤ Module.finrank k V + Module.finrank k U
    simp only [U, V]
    omega
end PositivityTheory.Xgn.JetKernelRank
