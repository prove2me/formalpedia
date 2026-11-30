-- Prove2me | solution 1 for LiCriterion.xiE1ProdWithMultiplicity_sq_eq_exp_mul_tprod_xiPairedLinearFactor_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:17.912468+00:00
-- url     : https://prove2.me/submissions/259f25ce-ce40-4c76-96a1-b81f50c05388

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_b6.hex_7b.Thm_LiCriterion_multipliable_xiE1ProdWithMultiplicity_term_of_genus_one
import Theorems.hex_a7.hex_fa.Thm_LiCriterion_summable_inv_mul_pairedZero_withMultiplicity_of_genus_one
import Theorems.hex_0f.hex_09.Thm_LiCriterion_multipliable_xiPairedLinearFactor_withMultiplicity_of_genus_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_64.hex_28.Thm_Hadamard_weierstrass_E_one
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma weierstrass_E_one_mul_paired_linear (ρ : NontrivialZero) (s : ℂ) :
    Hadamard.weierstrass_E 1 (s / ρ.val) *
        Hadamard.weierstrass_E 1 (s / (pairedZero ρ).val)
      =
    Complex.exp (s / (ρ.val * (pairedZero ρ).val)) *
      xiPairedLinearFactor ρ s := by
  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
  have hρ1 : (1 : ℂ) - ρ.val ≠ 0 := sub_ne_zero.mpr (NontrivialZero.ne_one ρ).symm
  have hsum :
      s / ρ.val + s / (1 - ρ.val) = s / (ρ.val * (1 - ρ.val)) := by
    field_simp [hρ0, hρ1]
    ring
  rw [Hadamard.weierstrass_E_one, Hadamard.weierstrass_E_one, pairedZero_val, xiPairedLinearFactor]
  calc
    (1 - s / ρ.val) * Complex.exp (s / ρ.val) *
      ((1 - s / (1 - ρ.val)) * Complex.exp (s / (1 - ρ.val)))
        = ((1 - s / ρ.val) * (1 - s / (1 - ρ.val))) *
            (Complex.exp (s / ρ.val) * Complex.exp (s / (1 - ρ.val))) := by
              ring_nf
    _ = ((1 - s / ρ.val) * (1 - s / (1 - ρ.val))) *
          Complex.exp (s / ρ.val + s / (1 - ρ.val)) := by
            rw [← Complex.exp_add]
    _ = ((1 - s / ρ.val) * (1 - s / (1 - ρ.val))) *
          Complex.exp (s / (ρ.val * (1 - ρ.val))) := by rw [hsum]
    _ = Complex.exp (s / (ρ.val * (1 - ρ.val))) * xiPairedLinearFactor ρ s := by
          simp [xiPairedLinearFactor, mul_comm]
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun i : XiZeroWithMultiplicity => (1 : ℝ) / ‖i.1.val‖ ^ 2)) (s : ℂ) :
    (xiE1ProdWithMultiplicity s) ^ 2 =
      Complex.exp
          (s * ∑' i : XiZeroWithMultiplicity, (1 : ℂ) / (i.1.val * (pairedZero i.1).val)) *
        ∏' i : XiZeroWithMultiplicity, xiPairedLinearFactor i.1 s := by
  classical
  let f : XiZeroWithMultiplicity → ℂ := fun i =>
    Hadamard.weierstrass_E 1 (s / i.1.val)
  let g : XiZeroWithMultiplicity → ℂ := fun i => f (pairedZeroWithMultiplicity i)
  let d : XiZeroWithMultiplicity → ℂ := fun i =>
    (1 : ℂ) / (i.1.val * (pairedZero i.1).val)
  let q : XiZeroWithMultiplicity → ℂ := fun i => xiPairedLinearFactor i.1 s
  have hf : Multipliable f := by
    simpa [f] using multipliable_xiE1ProdWithMultiplicity_term_of_genus_one s hgenus
  have hg : Multipliable g := by
    simpa [g, Function.comp_def, coe_pairedZeroWithMultiplicityEquiv] using
      (pairedZeroWithMultiplicityEquiv.multipliable_iff).2 hf
  have hd : Summable d := by
    simpa [d] using summable_inv_mul_pairedZero_withMultiplicity_of_genus_one hgenus
  have hq : Multipliable q := by
    simpa [q] using multipliable_xiPairedLinearFactor_withMultiplicity_of_genus_one s hgenus
  have htprod_g : (∏' i : XiZeroWithMultiplicity, g i) = ∏' i : XiZeroWithMultiplicity, f i := by
    simpa [g, coe_pairedZeroWithMultiplicityEquiv] using (pairedZeroWithMultiplicityEquiv.tprod_eq
    f)
  have hmul :
      (∏' i : XiZeroWithMultiplicity, f i * g i)
        =
      (∏' i : XiZeroWithMultiplicity, f i) * ∏' i : XiZeroWithMultiplicity, g i := by
    simpa using (hf.tprod_mul hg)
  have hexp :
      Multipliable (fun i : XiZeroWithMultiplicity => Complex.exp (s * d i)) := by
    simpa [Function.comp_def] using (hd.mul_left s).hasSum.cexp.multipliable
  have hsplit :
      (∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i) * q i)
        =
      (∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i)) *
        ∏' i : XiZeroWithMultiplicity, q i := by
    simpa using (hexp.tprod_mul hq)
  have hterm : ∀ i : XiZeroWithMultiplicity, f i * g i = Complex.exp (s * d i) * q i := by
    intro i
    dsimp [f, g, d, q]
    simpa [pairedZeroWithMultiplicity, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      weierstrass_E_one_mul_paired_linear i.1 s
  have hfg :
      (∏' i : XiZeroWithMultiplicity, f i * g i)
        =
      ∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i) * q i := by
    refine tprod_congr ?_
    intro i
    exact hterm i
  have hexp_tprod :
      (∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i))
        = Complex.exp (∑' i : XiZeroWithMultiplicity, s * d i) := by
    simpa [Function.comp_def] using (hd.mul_left s).hasSum.cexp.tprod_eq
  have hsum_mul :
      (∑' i : XiZeroWithMultiplicity, s * d i)
        = s * ∑' i : XiZeroWithMultiplicity, d i := by
    simpa using hd.tsum_mul_left s
  have : (∏' i : XiZeroWithMultiplicity, f i) ^ 2 =
      Complex.exp (s * ∑' i : XiZeroWithMultiplicity, d i) *
        ∏' i : XiZeroWithMultiplicity, q i := by
    calc
      (∏' i : XiZeroWithMultiplicity, f i) ^ 2
          = (∏' i : XiZeroWithMultiplicity, f i) * ∏' i : XiZeroWithMultiplicity, f i := by
              simp [pow_two]
      _ = (∏' i : XiZeroWithMultiplicity, f i) * ∏' i : XiZeroWithMultiplicity, g i := by
            simp [htprod_g]
      _ = ∏' i : XiZeroWithMultiplicity, f i * g i := by
            simpa using hmul.symm
      _ = ∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i) * q i := hfg
      _ = (∏' i : XiZeroWithMultiplicity, Complex.exp (s * d i)) *
            ∏' i : XiZeroWithMultiplicity, q i := hsplit
      _ = Complex.exp (∑' i : XiZeroWithMultiplicity, s * d i) *
            ∏' i : XiZeroWithMultiplicity, q i := by rw [hexp_tprod]
      _ = Complex.exp (s * ∑' i : XiZeroWithMultiplicity, d i) *
            ∏' i : XiZeroWithMultiplicity, q i := by rw [hsum_mul]
  simpa [xiE1ProdWithMultiplicity, f, d, q] using this
end LiCriterion
