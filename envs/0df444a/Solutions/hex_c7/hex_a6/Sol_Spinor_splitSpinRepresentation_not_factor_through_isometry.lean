-- Prove2me | solution 1 for Spinor.splitSpinRepresentation_not_factor_through_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:10.324176+00:00
-- url     : https://prove2.me/submissions/c469039c-5901-420f-9560-d6bee3890e0c

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_f9.hex_68.Thm_Spinor_HyperbolicPresentation_ambientSpinRepresentation_not_factor_through_isometry_of_pos_finrank
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.wittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_apply_ι
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.splitWittCliffordAction_apply_ι
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Q.wittIndex) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K (SpinorModule (R := K) (M := V) Q),
        Spinor.spinRepresentation Q = ρ.comp (Spinor.spinIsometryRepresentation (Q := Q)) := by
  have hW' : 0 < Module.finrank K (splitWittPresentation (K := K) Q hQ hsplit).W := by
    change 0 < Module.finrank K Q.wittSubspace
    rwa [Q.finrank_wittSubspace]
  simpa using
    (HyperbolicPresentation.ambientSpinRepresentation_not_factor_through_isometry_of_pos_finrank
      (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) hW')
end Spinor
