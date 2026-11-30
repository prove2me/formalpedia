-- Prove2me | solution 1 for Spinor.exists_ne_ne_of_two_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:03:01.426704+00:00
-- url     : https://prove2.me/submissions/b6ce09af-3c91-45ac-89c0-fd8fbca16ee4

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
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι) (i j : ι) :
    ∃ k : ι, k ≠ i ∧ k ≠ j := by
  by_contra h
  have hall : ∀ k : ι, k = i ∨ k = j := by
    intro k
    by_cases hki : k = i
    · exact Or.inl hki
    · by_cases hkj : k = j
      · exact Or.inr hkj
      · exfalso
        exact h ⟨k, hki, hkj⟩
  have hsubset : (Finset.univ : Finset ι) ⊆ {i, j} := by
    intro k hk
    rcases hall k with rfl | rfl
    · simp
    · simp
  have hle : Fintype.card ι ≤ ({i, j} : Finset ι).card := by
    simpa using Finset.card_le_card hsubset
  have hpair : ({i, j} : Finset ι).card ≤ 2 := by
    exact Finset.card_le_two
  exact (Nat.not_lt_of_ge (le_trans hle hpair)) hcard
end Spinor
