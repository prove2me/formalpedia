-- Prove2me | solution 1 for Spinor.finrank_hyperbolicIsotropicSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:08.398049+00:00
-- url     : https://prove2.me/submissions/e523ad4b-fa0c-48d0-8d12-4ee5c996d866

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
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



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
namespace Spinor
theorem _root_.solution {Q : QuadraticForm K V} {W : Submodule K V}
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module.finrank K (hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W) e) =
      Module.finrank K W := by
  dsimp [hyperbolicIsotropicSubmodule]
  calc
    Module.finrank K ((splitIsotropicSubmodule (K := K) (V := V) W).map e.symm.toLinearMap) =
        Module.finrank K (splitIsotropicSubmodule (K := K) (V := V) W) := by
          exact LinearEquiv.finrank_map_eq e.symm.toLinearEquiv _
    _ = Module.finrank K W := by
      exact LinearMap.finrank_range_of_inj
        (f := LinearMap.inr K (Module.Dual K W) W)
        LinearMap.inr_injective
end Spinor
