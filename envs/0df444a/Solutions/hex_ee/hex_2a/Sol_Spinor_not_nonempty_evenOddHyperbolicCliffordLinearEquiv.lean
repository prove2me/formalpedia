-- Prove2me | solution 1 for Spinor.not_nonempty_evenOddHyperbolicCliffordLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:23.115123+00:00
-- url     : https://prove2.me/submissions/a6871ee7-1ee7-460d-b623-ea11dc372d99

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_7a.hex_8e.Thm_Spinor_exists_evenHyperbolicCliffordParityProjector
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
namespace Spinor
theorem _root_.solution [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    letI := evenHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    letI := oddHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    ¬ Nonempty
      (evenExteriorSubmodule (K := K) W ≃ₗ[CliffordAlgebra.even Q]
        oddExteriorSubmodule (K := K) W) := by
  classical
  letI := evenHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
  letI := oddHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
  intro hEq
  rcases hEq with ⟨f⟩
  obtain ⟨a, haEven, haOdd⟩ :=
    exists_evenHyperbolicCliffordParityProjector (K := K) (Q := Q) (W := W) e
  let hone : evenExteriorSubmodule (K := K) W := ⟨1, by
    refine (mem_evenExteriorSubmodule_of_mem_exteriorPower (K := K) (W := W)
      (n := 0) (x := (1 : IsotropicExteriorModel (K := K) W))) ?_ (by simp)
    change (1 : IsotropicExteriorModel (K := K) W) ∈
      (LinearMap.range (ExteriorAlgebra.ι K : W →ₗ[K] IsotropicExteriorModel (K := K) W) ^ 0)
    rw [pow_zero]
    simp
  ⟩
  have hone_ne : hone ≠ 0 := by
    intro h
    have h' : (hone : IsotropicExteriorModel (K := K) W) = 0 := congrArg Subtype.val h
    exact one_ne_zero h'
  have hzero : f hone = 0 := by
    calc
      f hone = f (evenHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a hone) := by
                  rw [haEven hone]
      _ = oddHyperbolicCliffordAction (K := K) (Q := Q) (W := W) e a (f hone) := by
            simpa [evenHyperbolicClifford_smul_def, oddHyperbolicClifford_smul_def] using
              (map_smulₛₗ f a hone)
      _ = 0 := haOdd (f hone)
  have hone_eq_zero : hone = 0 := by
    exact f.injective (by simpa using hzero)
  exact hone_ne hone_eq_zero
end Spinor
