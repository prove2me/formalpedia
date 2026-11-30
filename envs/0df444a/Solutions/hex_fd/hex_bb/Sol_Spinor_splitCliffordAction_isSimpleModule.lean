-- Prove2me | solution 1 for Spinor.splitCliffordAction_isSimpleModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:02.099722+00:00
-- url     : https://prove2.me/submissions/6936cb12-fc3c-4b9e-bdcf-44c37947b940

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    IsSimpleModule (CliffordAlgebra (QuadraticForm.dualProd K W))
      (IsotropicExteriorModel (K := K) W) := by
  classical
  let b := Module.finBasis K W
  let σ : CliffordAlgebra (QuadraticForm.dualProd K W) →+*
      Module.End K (IsotropicExteriorModel (K := K) W) :=
    (splitCliffordAction (K := K) W).toRingHom
  letI : RingHomSurjective σ := ⟨splitCliffordAction_surjective (K := K) (W := W) b⟩
  let l :
      IsotropicExteriorModel (K := K) W →ₛₗ[σ]
        IsotropicExteriorModel (K := K) W :=
    { toFun := id
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        simp [σ, splitClifford_smul_def] }
  exact
    (LinearMap.isSimpleModule_iff_of_bijective (σ := σ) (l := l)
      (by simpa [l] using Function.bijective_id)).2 inferInstance
end Spinor
