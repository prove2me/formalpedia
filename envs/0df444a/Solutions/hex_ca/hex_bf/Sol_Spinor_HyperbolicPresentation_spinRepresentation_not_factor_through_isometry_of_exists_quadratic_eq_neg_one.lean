-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:33:04.89449+00:00
-- url     : https://prove2.me/submissions/d6b3e15e-62f6-4d05-8265-15b490561877

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_d7.hex_01.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_31.hex_84.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    [FiniteDimensional K V] (P : HyperbolicPresentation Q) (hQ : ∃ v : V, Q v = -1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  have hneq : (-1 : K) ≠ 1 := by
    intro h
    have h' : (0 : K) = 1 + 1 := by
      simpa using congrArg (fun t : K => t + 1) h
    have h2 : (2 : K) = 0 := by
      simpa [one_add_one_eq_two] using h'.symm
    exact two_ne_zero h2
  rcases hQ with ⟨v, hv⟩
  let x : spinGroup Q := ⟨-1, neg_one_mem_spinGroup_of_quadratic_eq_neg_one (Q := Q) v hv⟩
  apply spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
    (K := K) (Q := Q) P x (-1)
  · change (-1 : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) (-1)
    simp
  · exact hneq
end Spinor.HyperbolicPresentation
