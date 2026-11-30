-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:32:10.872822+00:00
-- url     : https://prove2.me/submissions/ca5b5459-f805-4367-8766-20d25483bfe5

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


section
namespace Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
section ModuleEndProjectiveHelpers
variable {M : Type*} [AddCommGroup M] [Module K M]
private theorem moduleEnd_algebraMap_ne_one_of_ne_one [Nontrivial M] (r : K) (hr : r ≠ 1) :
    algebraMap K (Module.End K M) r ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  intro h
  have hrv : r • v = v := by
    simpa [Algebra.smul_def] using congrArg (fun f : Module.End K M => f v) h
  have hzero : (r - 1) • v = 0 := by
    rw [sub_smul, hrv, one_smul, sub_self]
  rcases smul_eq_zero.mp hzero with hsub | hvzero
  · exact hr (sub_eq_zero.mp hsub)
  · exact hv hvzero
end ModuleEndProjectiveHelpers
namespace HyperbolicPresentation
variable {Q : QuadraticForm K V}
section FiniteDimensional
variable [FiniteDimensional K V]
section InvertibleTwo
variable [Invertible (2 : K)]
end InvertibleTwo
end FiniteDimensional
section InvertibleTwo
variable [Invertible (2 : K)]
section FiniteDimensional
variable [FiniteDimensional K V]
end FiniteDimensional
end InvertibleTwo
section SplitConstructor
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
end SplitConstructor
section WittFactorConstructor
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
end WittFactorConstructor
end HyperbolicPresentation
namespace WittPresentation
variable {Q : QuadraticForm K V}
section Constructors
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
end Constructors
end WittPresentation
section CanonicalWittPresentation
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
section InvertibleTwo
variable [Invertible (2 : K)]
end InvertibleTwo
end CanonicalWittPresentation
end Spinor
end

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    P.positiveChiralSpinRepresentation x ≠ 1 := by
  have hfinEven : 0 < Module.finrank K P.evenSpinorModule := by
    rw [P.finrank_evenSpinorModule hW]
    exact Nat.pow_pos (by decide)
  have hfin : 0 < Module.finrank K P.positiveChiralSpinorModule := by
    rw [positiveChiralSpinorModule_eq_evenSpinorModule (P := P)]
    exact hfinEven
  haveI : Nontrivial P.positiveChiralSpinorModule := Module.nontrivial_of_finrank_pos hfin
  rw [P.positiveChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x r hx]
  exact moduleEnd_algebraMap_ne_one_of_ne_one r hr
end Spinor.HyperbolicPresentation
