-- Prove2me | solution 1 for Spinor.splitCliffordAction_basisTransvectionCliffordUnit_eq_exteriorMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:39.886612+00:00
-- url     : https://prove2.me/submissions/1a761811-697a-48c3-9cb1-000ee47441ee

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_ab.hex_75.Thm_Spinor_splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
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
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    splitCliffordAction (K := K) W
        ((basisTransvectionCliffordUnit (K := K) (W := W) b t :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W)) =
      (ExteriorAlgebra.map
        ((basisTransvectionLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap := by
  have h := splitCliffordAction_dualProdTransvectionCliffordUnit_eq_exteriorMap_transvection
    (K := K) (V := V) (W := W) (-((t.c : K) • b.coord t.j)) (b t.i)
    (by simp [Module.Basis.coord_apply, t.hij])
  have hlin :
      ((LinearEquiv.transvection (f := -(-((t.c : K) • b.coord t.j))) (v := b t.i)
        (by simp [Module.Basis.coord_apply, t.hij])) : W →ₗ[K] W) =
      ((basisTransvectionLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W) := by
    ext v
    simp [basisTransvectionLinearEquiv]
  rw [hlin] at h
  exact h
end Spinor
