-- Prove2me | solution 1 for GlobalTheory.CM.TenDim.dim_eq_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:03:54.956769+00:00
-- url     : https://prove2.me/submissions/4a4ad2d6-fd15-40c7-a3da-5845fc2e783e

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Theorems.hex_97.hex_db.Thm_GlobalTheory_CM_TenDim_finrank_fibre
import Theorems.hex_67.hex_15.Thm_GlobalTheory_CM_TenDim_exists_isLieBasis
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenDim
namespace GlobalTheory.CM.TenDim
theorem _root_.solution {k O M : Type} [Field k] [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
    [Module.Finite O M] [Module.Projective O M] {G A : Over (Sp k)} [GrpObj G] [IsCommMonObj G]
    [GrpObj A] [IsCommMonObj A] {a : OAct O G} {b : OAct O A} (t : Serre.IsTensor A b G a M)
    (hG : SmoothOfRelativeDimension 1 G.hom) {n : ℕ} (hA : SmoothOfRelativeDimension n A.hom) :
    n = Module.finrank O M := by
  obtain ⟨v, hv⟩ := exists_isLieBasis G hG
  obtain ⟨w, hw⟩ := exists_isLieBasis A hA
  have h1 : Module.finrank k (Serre.Lie a) = 1 :=
    (Module.finrank_eq_card_basis (Serre.Lie.basis a hv)).trans (Fintype.card_fin 1)
  have hb : Function.Bijective (algebraMap k (Module.End k (Serre.Lie a))) := by
    have := Module.Finite.of_basis (Serre.Lie.basis a hv)
    rw [← Algebra.finrank_eq_one_iff_bijective_algebraMap, Module.finrank_linearMap, h1]
  let e := RingEquiv.ofBijective _ hb
  let τ : O →+* k := e.symm.toRingHom.comp (Module.toModuleEnd k (Serre.Lie a))
  have hτ : Serre.Lie.eig a τ = ⊤ := eq_top_iff.2 fun u _ => Serre.Lie.mem_eig_iff.2 fun x =>
    (LinearMap.congr_fun (e.apply_symm_apply (Module.toModuleEnd k (Serre.Lie a) x)) u).symm
  letI : Algebra O k := τ.toAlgebra
  have e' := t.lieEquivScalar b (N := k)
    ((Serre.Lie.basis a hv).equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) k k).symm hτ
  rw [← finrank_fibre O M k, e'.finrank_eq, Module.finrank_eq_card_basis (Serre.Lie.basis b hw),
    Fintype.card_fin]
end GlobalTheory.CM.TenDim
