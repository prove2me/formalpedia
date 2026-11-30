-- Prove2me | solution 1 for Spinor.dualProd_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:08.632257+00:00
-- url     : https://prove2.me/submissions/adf59b5f-3d17-4387-96bf-a298fab78e17

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    (QuadraticForm.dualProd K W).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot]
  ext x
  constructor
  · intro hx
    rcases (QuadraticMap.mem_radical_iff'.mp hx) with ⟨hxQ, hxrad⟩
    have hxQ' : x.1 x.2 = 0 := by
      simpa [QuadraticForm.dualProd] using hxQ
    have hx₁ : x.1 = 0 := by
      ext w
      have htest := hxrad (0, w)
      simpa [QuadraticForm.dualProd, hxQ'] using htest
    have hx₂eval : Module.Dual.eval K W x.2 = 0 := by
      ext d
      have htest := hxrad (d, 0)
      simpa [QuadraticForm.dualProd, hxQ'] using htest
    have hx₂ : x.2 = 0 := Module.eval_apply_injective K (V := W) (by
      simpa using hx₂eval)
    ext <;> simp [hx₁, hx₂]
  · intro hx
    subst x
    simp
end Spinor
