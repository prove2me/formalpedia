-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Balanced.rightRegular_weighted_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:40.806474+00:00
-- url     : https://prove2.me/submissions/39400c6d-451b-49f2-a11c-a64625517b9d

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_87.hex_b2.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRegularTrace
import Definitions.hex_73.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRightUnit
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
import Definitions.hex_b8.hex_a7.Def_WeilConjectures_CurveTrace_PerfectWeightedTensorTrace
import Theorems.hex_9f.hex_1e.Thm_WeilConjectures_CurveTrace_Balanced_hsTrace_weightedTensorEnd
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.Balanced

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]


theorem _root_.WeilConjectures.CurveTrace.Balanced.rightRegularEquiv_weighted_square (f : M →ₗ[Aᵐᵒᵖ] M) (a : A) :
    (WeilConjectures.CurveTrace.Balanced.rightRegularEquiv k A M).toLinearMap.comp
      (WeilConjectures.CurveTrace.Balanced.weightedTensorEnd k A A f (LinearMap.mulRight A a)) =
      (WeilConjectures.CurveTrace.Balanced.rightWeightedOperator k A M f a).comp (WeilConjectures.CurveTrace.Balanced.rightRegularEquiv k A M).toLinearMap := by
  apply WeilConjectures.CurveTrace.Balanced.hom_ext
  intro m b
  change MulOpposite.op (b * a) • f m =
    MulOpposite.op a • f (MulOpposite.op b • m)
  rw [f.map_smul]
  exact mul_smul (MulOpposite.op a) (MulOpposite.op b) (f m)

end WeilConjectures.CurveTrace.Balanced

end

end

section

noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.Balanced

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
  [Module.Finite k A] [Module.Projective k A]

theorem _root_.solution (f : M →ₗ[Aᵐᵒᵖ] M) (a : A) :
    letI : Module.Finite k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleFinite k A M
    letI : Module.Projective k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleProjective k A M
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.rightWeightedOperator k A M f a)) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A A (LinearMap.mulRight A a) (WeilConjectures.CurveTrace.hsTrace f) := by
  letI : Module.Finite k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleFinite k A M
  letI : Module.Projective k M := WeilConjectures.CurveTrace.Balanced.rightRegular_moduleProjective k A M
  letI : Module.Finite k (WeilConjectures.CurveTrace.Balanced.Tensor k A M A) :=
    WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := A)
  letI : Module.Projective k (WeilConjectures.CurveTrace.Balanced.Tensor k A M A) :=
    WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := A)
  let e := WeilConjectures.CurveTrace.Balanced.rightRegularEquiv k A M
  let w := WeilConjectures.CurveTrace.Balanced.weightedTensorEnd k A A f (LinearMap.mulRight A a)
  have he : (e.toLinearMap.comp w).comp e.symm.toLinearMap = WeilConjectures.CurveTrace.Balanced.rightWeightedOperator k A M f a := by
    ext y
    have h := LinearMap.congr_fun (WeilConjectures.CurveTrace.Balanced.rightRegularEquiv_weighted_square k A M f a) (e.symm y)
    change e (w (e.symm y)) =
      WeilConjectures.CurveTrace.Balanced.rightWeightedOperator k A M f a (e (e.symm y)) at h
    rw [e.apply_symm_apply] at h
    exact h
  have ht := WeilConjectures.CurveTrace.hsTrace_conj e w
  rw [he] at ht
  exact (congrArg WeilConjectures.CurveTrace.traceQuotAddEquiv ht).trans
    (WeilConjectures.CurveTrace.Balanced.hsTrace_weightedTensorEnd k A A f (LinearMap.mulRight A a))

end WeilConjectures.CurveTrace.Balanced

end

end
