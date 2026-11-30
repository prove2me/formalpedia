-- Prove2me | solution 1 for Spinor.dualProdLineScalingHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:34.130139+00:00
-- url     : https://prove2.me/submissions/5a7602b8-8cfd-4f12-a499-37e81c87294b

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
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    Function.Injective (dualProdLineScalingHom (K := K)) := by
  intro t s h
  have hscaling :
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit t) =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K) (LinearEquiv.smulOfUnit s) := by
    simpa [dualProdLineScalingHom] using h
  have hsnd : (t : K) = (s : K) := by
    have h' :=
      congrArg
        (fun g : (QuadraticForm.dualProd K K).specialOrthogonalGroup =>
          Prod.snd (g.1 (0, (1 : K)))) hscaling
    change Prod.snd ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
        (LinearEquiv.smulOfUnit t)).1 (0, (1 : K))) =
      Prod.snd ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
        (LinearEquiv.smulOfUnit s)).1 (0, (1 : K))) at h'
    have ht_eval :
        Prod.snd ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
          (LinearEquiv.smulOfUnit t)).1 (0, (1 : K))) = (t : K) := by
      rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := t) (d := 0)
        (u := 1)]
      simp
    have hs_eval :
        Prod.snd ((dualProdSpecialOrthogonalOfLinearEquiv (K := K) (W := K)
          (LinearEquiv.smulOfUnit s)).1 (0, (1 : K))) = (s : K) := by
      rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit (K := K) (a := s) (d := 0)
        (u := 1)]
      simp
    rw [ht_eval, hs_eval] at h'
    exact h'
  exact Units.ext hsnd
end Spinor
