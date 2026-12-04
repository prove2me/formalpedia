-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:52.338197+00:00
-- url     : https://prove2.me/submissions/0f502e86-aa55-4dc0-a4fb-28fe6ae44c3c

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_ZH_GradedCharts_proj_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_90.hex_99.Thm_GlobalTheory_ZH_OpenPart_isOpen_supI_subset
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_24.hex_72.Thm_GlobalTheory_ZH_exists_basis_adapted_to_idempotents
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution [hA : ArithBase o Ω] (hB : BaseFacts S M U₀ EE) (Q : Clos ρ M U₀ EE) (z : M.Z) :
    ∃ (W : M.Z.Opens) (l : Q.Λ) (A A' : Matrix S.J S.J Ω) (wt : S.J → (S.TT M z →+ ZMod S.N)),
      IsAffineOpen W ∧ z ∈ W ∧ W ≤ Q.W l ∧ (∀ x ∈ W, S.supI M z ⊆ S.supI M x) ∧
      (∀ x ∈ W, ∀ i j, A i j ∈ M.O x ∧ A' i j ∈ M.O x) ∧ A' * A = 1 ∧
      ∀ i, (S.proj _ (wt i)).map (algebraMap o Ω) *ᵥ (A * Q.B l) i = (A * Q.B l) i := by
  have : IsDomain o := hA.inj.isDomain
  have := FreeNear.finite_char S (S.TT M z)
  have := Fintype.ofFinite (S.TT M z →+ ZMod S.N)
  obtain ⟨hmul, hsum⟩ := FreeNear.proj_orthogonal S _ (hB.free z).1
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Q.cover.ge (Set.mem_univ z))
  set P : (S.TT M z →+ ZMod S.N) → Matrix S.J S.J Ω := fun c => (algebraMap o Ω).mapMatrix (S.proj _ c) with hP
  have h : ∀ c i, ∃ a : S.J → M.O z, ∑ j, a j • Q.B l j = P c *ᵥ Q.B l i := fun c i => by
    refine (Submodule.mem_span_range_iff_exists_fun (M.O z) (v := fun j k => Q.B l j k)).1 ?_
    exact (Q.basis l z hl).le (proj_mem hB z c ((Q.basis l z hl).ge (Submodule.subset_span ⟨i, rfl⟩)))
  choose a ha using h
  let inc := (M.O z).val.toRingHom.mapMatrix (m := S.J)
  have hinc : Function.Injective inc := Matrix.map_injective Subtype.val_injective
  let e : (S.TT M z →+ ZMod S.N) → Matrix S.J S.J (M.O z) := fun c => (Matrix.of (a c))ᵀ
  have he : ∀ c, (Q.B l)ᵀ * inc (e c) = P c * (Q.B l)ᵀ := fun c => by
    ext k i
    have := congrFun (ha c i) k
    simp only [Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  have hu : IsUnit (Q.B l)ᵀ := (Matrix.isUnit_transpose _).2 (IsUnit.of_mul_eq_one_right _ (Q.c_inv l))
  obtain ⟨κ, col, hdet, -⟩ := exists_basis_adapted_to_idempotents (M.O z) S.J _ e
    (fun c c' => hinc (hu.mul_left_cancel (by
      rw [map_mul, ← Matrix.mul_assoc, he, Matrix.mul_assoc, he, ← Matrix.mul_assoc, hP, ← map_mul, hmul]
      split_ifs
      · exact (he c).symm
      · simp)))
    (hinc (hu.mul_left_cancel (by
      rw [map_sum, Matrix.mul_sum, map_one]
      simp only [he]
      rw [← Matrix.sum_mul, hP, ← map_sum, hsum, map_one, Matrix.one_mul, Matrix.mul_one])))
  set A₀ : Matrix S.J S.J (M.O z) := Matrix.of fun i j => e (κ i) j (col i) with hA₀
  let V : M.Z.Opens := ⟨⋂ i, ⋂ j, {x | inc A₀ i j ∈ M.O x} ∩ {x | inc A₀⁻¹ i j ∈ M.O x},
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (M.isOpen_setOf_mem_O _).inter (M.isOpen_setOf_mem_O _)⟩
  obtain ⟨W, hW, hz, hle⟩ := exists_isAffineOpen_mem_and_subset (x := z)
    (U := Q.W l ⊓ ⟨_, OpenPart.isOpen_supI_subset (S := S) z⟩ ⊓ V)
    ⟨⟨hl, fun _ h => h⟩, Set.mem_iInter₂.2 fun i j => ⟨(A₀ i j).2, (A₀⁻¹ i j).2⟩⟩
  refine ⟨W, l, inc A₀, inc A₀⁻¹, κ, hW, hz, fun x hx => (hle hx).1.1, fun x hx => (hle hx).1.2,
    fun x hx i j => Set.mem_iInter₂.1 (hle hx).2 i j, ?_, fun i => ?_⟩
  · rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  · have e1 : (inc A₀ * Q.B l) i = P (κ i) *ᵥ Q.B l (col i) := by
      rw [← ha]
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]
      rfl
    rw [e1, Matrix.mulVec_mulVec]
    congr 1
    exact (map_mul (algebraMap o Ω).mapMatrix _ _).symm.trans (congrArg _ ((hmul _ _).trans (if_pos rfl)))
end GlobalTheory.ZH.GradedCharts
