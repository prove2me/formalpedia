-- Prove2me | solution 1 for Palomar.splitLevi_mem_spin_isometry_range_iff_det_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T09:41:16.062056+00:00
-- url     : https://prove2.me/submissions/037a9569-7038-488a-9101-60efe549b7a3

import Definitions.hex_de.hex_1f.Def_Spinor
import Definitions.hex_79.hex_a6.Def_Spinor_Solution
import Theorems.hex_be.hex_0e.Thm_Palomar_spinIsometryEquiv_apply
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1f.hex_9e.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_append
import Theorems.hex_17.hex_aa.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_cons
import Theorems.hex_cc.hex_9b.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_nil
import Theorems.hex_b4.hex_6f.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_reverse
import Theorems.hex_9d.hex_1b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append
import Theorems.hex_c2.hex_b1.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
import Theorems.hex_0d.hex_3d.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
import Theorems.hex_d0.hex_c0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
import Theorems.hex_af.hex_99.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_self
import Theorems.hex_8f.hex_6b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons
import Theorems.hex_b1.hex_7a.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
import Theorems.hex_a9.hex_f0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_nil
import Theorems.hex_75.hex_69.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_reverse
import Theorems.hex_52.hex_2f.Thm_Spinor_cliffordVectorProductNormScalar_append
import Theorems.hex_55.hex_fc.Thm_Spinor_cliffordVectorProductNormScalar_cons
import Theorems.hex_bb.hex_14.Thm_Spinor_cliffordVectorProductNormScalar_nil
import Theorems.hex_2f.hex_cc.Thm_Spinor_cliffordVectorProductNormScalar_reverse
import Theorems.hex_fd.hex_d6.Thm_Spinor_cliffordVectorProduct_append
import Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
import Theorems.hex_74.hex_2c.Thm_Spinor_cliffordVectorProduct_map_invertibleQuadraticVector_val
import Theorems.hex_3f.hex_ba.Thm_Spinor_cliffordVectorProduct_nil
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_74.hex_f0.Thm_Spinor_coe_cliffordInvertibleVectorNormUnit
import Theorems.hex_b8.hex_8b.Thm_Spinor_coe_cliffordInvertibleVectorProductNormUnit
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_reverse
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_middle_self_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_self
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_map_invertibleQuadraticVector_val
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.coe_cliffordInvertibleVectorNormUnit
attribute [local simp] Spinor.coe_cliffordInvertibleVectorProductNormUnit
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul


attribute [local simp] Palomar.spinIsometryEquiv_apply
section
namespace Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]
private theorem spinIsometryEquiv_eq_spinor (x : spinGroup Q) :
    spinIsometryEquiv Q x = Spinor.spinIsometryEquiv (Q := Q) x := by
  apply DFunLike.ext _ _
  intro m
  rfl
end Palomar
end

set_option autoImplicit false
open Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]
namespace Palomar
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K V] [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (g : W ≃ₗ[K] W) :
    QuadraticForm.dualProdIsometry (R := K) g ∈
        Set.range (spinIsometryEquiv (Q := QuadraticForm.dualProd K W)) ↔
      ∃ u : Kˣ, LinearEquiv.det g = u ^ 2 := by
  constructor
  · rintro ⟨s, hs⟩
    have hmem :
        Spinor.dualProdSpecialOrthogonalOfLinearEquiv (K := K) g ∈
          MonoidHom.range
            (Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional
              (Q := QuadraticForm.dualProd K W)) := by
      refine ⟨s, ?_⟩
      apply Subtype.ext
      simpa [Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional,
        Spinor.spinSpecialOrthogonalRepresentation,
        Spinor.spinIsometryRepresentation_apply,
        Spinor.dualProdSpecialOrthogonalOfLinearEquiv] using
        (spinIsometryEquiv_eq_spinor (Q := QuadraticForm.dualProd K W) s).symm.trans hs
    exact
      (Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_iff_exists_det_eq_sq
        (K := K) (V := V) b i g).mp hmem
  · rintro ⟨u, hu⟩
    have hmem :=
      (Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_iff_exists_det_eq_sq
        (K := K) (V := V) b i g).mpr ⟨u, hu⟩
    rcases hmem with ⟨s, hs⟩
    have hs' :
        Spinor.spinIsometryEquiv (Q := QuadraticForm.dualProd K W) s =
          QuadraticForm.dualProdIsometry (R := K) g := by
      apply congrArg Subtype.val at hs
      simpa [Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional,
        Spinor.spinSpecialOrthogonalRepresentation,
        Spinor.spinIsometryRepresentation_apply,
        Spinor.dualProdSpecialOrthogonalOfLinearEquiv] using hs
    exact ⟨s, (spinIsometryEquiv_eq_spinor (Q := QuadraticForm.dualProd K W) s).trans hs'⟩
end Palomar
