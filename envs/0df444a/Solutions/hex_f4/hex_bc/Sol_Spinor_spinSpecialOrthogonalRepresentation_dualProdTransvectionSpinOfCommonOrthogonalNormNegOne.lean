-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:02:57.138142+00:00
-- url     : https://prove2.me/submissions/b6cc5f93-2d97-4476-bbbe-3f609291f5d7

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_51.hex_21.Thm_Spinor_dualProdTransvectionCliffordUnit_conjAct_eq_transvection
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (c : Module.Dual K W × W)
    (hc : QuadraticForm.dualProd K W c = -1)
    (hac : QuadraticMap.polar (QuadraticForm.dualProd K W) (δ, 0) c = 0)
    (hbc : QuadraticMap.polar (QuadraticForm.dualProd K W) (0, w) c = 0) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)
        (dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
          (K := K) (W := W) δ w hδ c hc hac hbc) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) := by
  let xU : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ :=
    dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ
  let s : spinGroup (QuadraticForm.dualProd K W) :=
    dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
      (K := K) (W := W) δ w hδ c hc hac hbc
  change spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W) s =
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
      (LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ))
  apply Subtype.ext
  apply DFunLike.ext
  intro z
  apply cliffordIota_injective (Q := QuadraticForm.dualProd K W)
  have hUnits : spinGroup.toUnits s = xU := by
    ext
    rfl
  rw [coe_spinSpecialOrthogonalRepresentationFiniteDimensional]
  rw [spinIsometryRepresentation_apply, spinIsometryEquiv_apply]
  rw [spinLinearRepresentation_apply, spinLinearEquiv_ι]
  rw [hUnits]
  exact dualProdTransvectionCliffordUnit_conjAct_eq_transvection
    (K := K) (W := W) (δ := δ) (w := w) hδ (d := z.1) (u := z.2)
end Spinor
