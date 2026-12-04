-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.hypEmb_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:15:57.546996+00:00
-- url     : https://prove2.me/submissions/fa5dd543-f122-4268-ae2e-c4807ca7d241

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_62.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PHypEmb
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_ee.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_basicOpen_X
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_69.hex_16.Thm_P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353
import Theorems.hex_b9.hex_fb.Thm_P2M_GlobalTheory_ProjSpace_linear__str_46b4411a7448
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum
open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem sec_sub (k : Type) [Field k] (d : ℕ) (a : MvPolynomial (Fin (d + 2)) k) :
    a - rename Fin.succ (killCompl (R := k) (Fin.succ_injective (d + 1)) a) ∈
      Ideal.span {(X 0 : MvPolynomial (Fin (d + 2)) k)} := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    rw [map_mul, map_mul]
    cases n using Fin.cases with
    | zero =>
      have h0 : killCompl (R := k) (Fin.succ_injective (d + 1)) (X 0) = 0 := by
        simp [killCompl, aeval_X, Fin.succ_ne_zero]
      rw [h0, map_zero, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    | succ j =>
      have h1 : rename Fin.succ (killCompl (R := k) (Fin.succ_injective (d + 1)) (X j.succ)) =
          X j.succ := by
        simp [killCompl, aeval_X]
      rw [h1, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem off_hyp (k : Type) [Field k] (d : ℕ) :
    Off (GlobalTheory.ProjSpace.linearι k (Fin.succ_injective (d + 1))) (GlobalTheory.ProjSpace.chart k (d + 1) 0) := by
  unfold Off
  ext x
  constructor
  · rintro hx ⟨y, rfl⟩
    have hb := GlobalTheory.ProjSpace.linearι_preimage_chart_of_notMem k (Fin.succ_injective (d + 1))
      (k := 0) (by simp [Fin.succ_ne_zero])
    have hy : y ∈ GlobalTheory.ProjSpace.linearι k (Fin.succ_injective (d + 1)) ⁻¹ᵁ
        GlobalTheory.ProjSpace.chart k (d + 1) 0 := hx
    rw [hb] at hy
    exact hy
  · intro hx
    by_contra hc
    have h0 : (X 0 : MvPolynomial (Fin (d + 2)) k) ∈ x.asHomogeneousIdeal := by
      by_contra h
      exact hc h
    let ρ : GlobalTheory.ProjSpace.grading k d →+*ᵍ GlobalTheory.ProjSpace.grading k (d + 1) :=
      { toRingHom := (rename (R := k) Fin.succ).toRingHom
        map_mem := fun {i a} ha => by
          have ha' := (mem_homogeneousSubmodule _ _).1 ha
          exact (mem_homogeneousSubmodule _ _).2 (ha'.rename_isHomogeneous) }
    have hρ : ∀ a, ρ a = rename Fin.succ a := fun a => rfl
    have hrel : ¬ HomogeneousIdeal.irrelevant (GlobalTheory.ProjSpace.grading k d) ≤
        x.asHomogeneousIdeal.comap ρ := by
      intro hle
      have htop := GroundTheory.Arith.SchemeCoh.ProjSpace.iSup_basicOpen_X (A := k) (n := d + 1)
      have hxm : x ∈ (⊤ : (Proj (GlobalTheory.ProjSpace.grading k (d + 1))).Opens) := trivial
      rw [← htop, TopologicalSpace.Opens.mem_iSup] at hxm
      obtain ⟨j, hj⟩ := hxm
      cases j using Fin.cases with
      | zero => exact hj h0
      | succ i =>
        have hi := hle (GroundTheory.Arith.SchemeCoh.ProjSpace.X_mem_irrelevant (A := k) (n := d) i)
        change ρ (X i) ∈ x.asHomogeneousIdeal at hi
        rw [hρ, rename_X] at hi
        exact hj hi
    let y : ProjectiveSpectrum (GlobalTheory.ProjSpace.grading k d) :=
      ⟨x.asHomogeneousIdeal.comap ρ, x.2.comap ρ, hrel⟩
    apply hx
    refine ⟨y, ?_⟩
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.toIdeal_injective
    ext a
    change rename Fin.succ (killCompl (R := k) (Fin.succ_injective (d + 1)) a) ∈
      x.asHomogeneousIdeal ↔ a ∈ x.asHomogeneousIdeal
    have hs := sec_sub k d a
    have hs' : a - rename Fin.succ (killCompl (R := k) (Fin.succ_injective (d + 1)) a) ∈
        x.asHomogeneousIdeal.toIdeal :=
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 h0)) hs
    constructor
    · intro h
      have h2 := Ideal.add_mem _ hs' h
      rwa [sub_add_cancel] at h2
    · intro h
      have h2 := Ideal.sub_mem _ h hs'
      rwa [sub_sub_cancel] at h2
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.HypEmb := by
  intro k _ d
  refine ⟨GlobalTheory.ProjSpace.linearι k (Fin.succ_injective (d + 1)), GlobalTheory.ProjSpace.chart k (d + 1) 0, inferInstance,
    GlobalTheory.ProjSpace.linearι_str k _, off_hyp k d, ⟨chartIso k d⟩⟩
end UpperTheory.Gal.KunnethLefschetz
