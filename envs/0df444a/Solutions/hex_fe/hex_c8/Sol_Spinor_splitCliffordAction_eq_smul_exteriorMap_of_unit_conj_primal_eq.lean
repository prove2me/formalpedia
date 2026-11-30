-- Prove2me | solution 1 for Spinor.splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:38.896059+00:00
-- url     : https://prove2.me/submissions/f615fcdb-2a86-4381-81dd-6d4a4a52aec6

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_72.hex_1a.Thm_Spinor_eq_smul_exteriorMap_of_map_one_and_wedgeAction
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
    {W : Submodule K V} [FiniteDimensional K W]
    (x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) (g : W ≃ₗ[K] W) (c : K)
    (hprimal : ∀ w : W,
        ConjAct.toConjAct x •
            CliffordAlgebra.ι (QuadraticForm.dualProd K W) ((0 : Module.Dual K W), w) =
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, g w))
    (h1 : splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        algebraMap K (IsotropicExteriorModel (K := K) W) c) :
    splitCliffordAction (K := K) W (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
      c • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let A : Module.End K (IsotropicExteriorModel (K := K) W) :=
    splitCliffordAction (K := K) W (x : CliffordAlgebra Qd)
  have hmul (a : CliffordAlgebra Qd) :
      ConjAct.toConjAct x • a * (x : CliffordAlgebra Qd) =
        (x : CliffordAlgebra Qd) * a := by
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
    have hunit :
        (((↑(x⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
          (x : CliffordAlgebra Qd)) = 1 := by
      change (((x⁻¹) * x : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) = 1
      simp
    calc
      (x : CliffordAlgebra Qd) * a *
            ((↑(x⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
          (x : CliffordAlgebra Qd)
          = (x : CliffordAlgebra Qd) * a *
              ((((↑(x⁻¹) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd) *
                (x : CliffordAlgebra Qd))) := by
                  rw [mul_assoc]
      _ = (x : CliffordAlgebra Qd) * a * 1 := by rw [hunit]
      _ = (x : CliffordAlgebra Qd) * a := by simp
  have hsplitprimal (w : W) (y : IsotropicExteriorModel (K := K) W) :
      splitCliffordAction (K := K) W
          (CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) y =
        wedgeAction (K := K) W w y := by
    simpa [Qd, splitGeneratorAction] using
      (splitCliffordAction_apply_ι (K := K) (W := W)
        (x := ((0 : Module.Dual K W), w)) (y := y))
  have hwedge :
      ∀ w y,
        A (wedgeAction (K := K) W w y) =
          wedgeAction (K := K) W (g w) (A y) := by
    intro w y
    have hιw :
        ConjAct.toConjAct x •
            CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w) =
          CliffordAlgebra.ι Qd (0, g w) := by
      simpa [Qd] using hprimal w
    calc
      A (wedgeAction (K := K) W w y)
          = splitCliffordAction (K := K) W
              ((x : CliffordAlgebra Qd) *
                CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w)) y := by
                  rw [← hsplitprimal]
                  simp [A, map_mul]
      _ = splitCliffordAction (K := K) W
            (ConjAct.toConjAct x • CliffordAlgebra.ι Qd ((0 : Module.Dual K W), w) *
              (x : CliffordAlgebra Qd)) y := by
              rw [hmul]
      _ = wedgeAction (K := K) W (g w) (A y) := by
            rw [hιw, ← hsplitprimal]
            simp [A, map_mul]
  let b := Module.finBasis K W
  exact eq_smul_exteriorMap_of_map_one_and_wedgeAction
    (K := K) (V := V) (W := W) b (g : W →ₗ[K] W) A c h1 hwedge
end Spinor
