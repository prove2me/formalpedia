-- Prove2me | solution 1 for LiCriterion.taylorCoeff_xiPairedLinearFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:23.596125+00:00
-- url     : https://prove2.me/submissions/ba934197-037a-4515-a79f-b0a18feeaee7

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
import Theorems.hex_91.hex_77.Thm_LiCriterion_phi_eq
import Theorems.hex_5a.hex_6b.Thm_LiCriterion_logDeriv_eq_rootLogDeriv
import Theorems.hex_a4.hex_f9.Thm_LiCriterion_phi_differentiable
import Theorems.hex_7d.hex_a2.Thm_LiCriterion_taylorCoeff_finite_Li
import Theorems.hex_df.hex_cd.Thm_LiCriterion_taylorCoeff_singleLinearFactor
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma iteratedDeriv_const_mul_field (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    iteratedDeriv n (fun z => c * f z) x = c * iteratedDeriv n f x := by
  induction n generalizing x with
  | zero =>
      simp [iteratedDeriv_zero]
  | succ n ih =>
      have ih_fun : iteratedDeriv n (fun z => c * f z) = fun y => c * iteratedDeriv n f y := by
        funext y
        exact ih y
      simp [iteratedDeriv_succ]
private lemma taylorCoeff_square_singleLinearFactor (ρ : NontrivialZero) (n : ℕ) :
    taylorCoeff (fun s : ℂ => (1 - s / ρ.val) ^ 2) n = (2 : ℂ) * liSummand n ρ := by
  let f : ℂ → ℂ := fun s => 1 - s / ρ.val
  let g1 : ℂ → ℂ := logDeriv (phi (fun s : ℂ => (1 - s / ρ.val) ^ 2))
  let g2 : ℂ → ℂ := fun z => (2 : ℂ) * _root_.logDeriv (phi f) z
  have hEqOn : Set.EqOn g1 g2 (Metric.ball (0 : ℂ) (1 : ℝ)) := by
    intro z hz
    have hz' : ‖z‖ < (1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hf_diff : DifferentiableAt ℂ (phi f) z := by
      have hf_entire : Differentiable ℂ f := by
        dsimp [f]
        fun_prop
      exact phi_differentiable hf_entire hz'
    have hpow := logDeriv_fun_pow (f := phi f) (x := z) hf_diff 2
    have hphi : phi (fun s : ℂ => (1 - s / ρ.val) ^ 2) = fun x : ℂ => (phi f x) ^ 2 := by
      funext x
      simp [phi, f]
    simpa [g1, g2, hphi, LiCriterion.logDeriv, _root_.logDeriv] using hpow
  have hsopen : IsOpen (Metric.ball (0 : ℂ) (1 : ℝ)) := Metric.isOpen_ball
  have hEqIter : iteratedDeriv n g1 0 = iteratedDeriv n g2 0 := by
    have hEqOn' := Set.EqOn.iteratedDeriv_of_isOpen (f := g1) (g := g2)
      (s := Metric.ball (0 : ℂ) (1 : ℝ)) hEqOn hsopen n
    have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 : ℝ) := by
      simp [Metric.mem_ball]
    exact hEqOn' hmem
  have hEqIter' : (deriv^[n] g1) 0 = (deriv^[n] g2) 0 := by
    simpa [iteratedDeriv_eq_iterate] using hEqIter
  have hconst :
      (deriv^[n] g2) 0 = (2 : ℂ) * (deriv^[n] (_root_.logDeriv (phi f))) 0 := by
    simpa only [g2, iteratedDeriv_eq_iterate] using
      (iteratedDeriv_const_mul_field n (2 : ℂ) (_root_.logDeriv (phi f)) 0)
  have hsingle : taylorCoeff f n = liSummand n ρ := taylorCoeff_singleLinearFactor ρ n
  have hsingle' : (deriv^[n] (_root_.logDeriv (phi f))) 0 / n.factorial = liSummand n ρ := by
    simpa [taylorCoeff, f, logDeriv_eq_rootLogDeriv] using hsingle
  simp [taylorCoeff, g1, hEqIter', hconst, hsingle', f, mul_div_assoc]
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (ρ : NontrivialZero) (n : ℕ) :
    taylorCoeff (xiPairedLinearFactor ρ) n = liPairedSummand n ρ := by
  classical
  by_cases hne : (ρ.val : ℂ) = (pairedZero ρ).val
  · have hpair : pairedZero ρ = ρ := by
      exact Subtype.ext hne.symm
    have hsq :
        xiPairedLinearFactor ρ = fun s : ℂ => (1 - s / ρ.val) ^ 2 := by
      funext s
      simp [xiPairedLinearFactor, hpair, pow_two]
    calc
      taylorCoeff (xiPairedLinearFactor ρ) n
          = taylorCoeff (fun s : ℂ => (1 - s / ρ.val) ^ 2) n := by
              simpa using congrArg (fun g : ℂ → ℂ => taylorCoeff g n) hsq
      _ = (2 : ℂ) * liSummand n ρ := taylorCoeff_square_singleLinearFactor ρ n
      _ = liPairedSummand n ρ := by
            simp [liPairedSummand, hpair, two_mul]
  · let S : Finset ℂ := {ρ.val, (pairedZero ρ).val}
    have hS0 : (0 : ℂ) ∉ S := by
      have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
      have hpair0 : ((pairedZero ρ).val : ℂ) ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
      intro h0
      have h0' : (0 : ℂ) = ρ.val ∨ (0 : ℂ) = (pairedZero ρ).val := by
        simpa [S, eq_comm] using h0
      rcases h0' with h0ρ | h0pair
      · exact hρ0 h0ρ.symm
      · exact hpair0 h0pair.symm
    have hS1 : ∀ x ∈ S, x ≠ (1 : ℂ) := by
      intro x hx
      have hx' : x = ρ.val ∨ x = (pairedZero ρ).val := by
        simpa [S] using hx
      rcases hx' with rfl | rfl
      · exact NontrivialZero.ne_one ρ
      · exact NontrivialZero.ne_one (pairedZero ρ)
    have hfinite :
        taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n
          = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := by
      have hphiS :
          phi (fun s : ℂ => ∏ x ∈ S, (1 - s / x))
            =
          (fun z : ℂ => ∏ x ∈ S, (1 + -((1 + -z)⁻¹ / x))) := by
        funext z
        simp [phi, one_div, sub_eq_add_neg]
      have hfin :=
        taylorCoeff_finite_Li (S := S) hS0 n (by
          intro x hx
          exact hS1 x hx)
      simpa [taylorCoeff, hphiS, sub_eq_add_neg, phi_eq] using hfin
    have hprod :
        xiPairedLinearFactor ρ = fun s : ℂ => ∏ x ∈ S, (1 - s / x) := by
      funext s
      rw [xiPairedLinearFactor]
      simpa [S] using
        (Finset.prod_pair (f := fun x : ℂ => 1 - s / x) (a := ρ.val)
          (b := (pairedZero ρ).val) hne).symm
    calc
      taylorCoeff (xiPairedLinearFactor ρ) n
          = taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n := by
              simpa using congrArg (fun g : ℂ → ℂ => taylorCoeff g n) hprod
      _ = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := hfinite
      _ = liPairedSummand n ρ := by
            have hsum_pair :
                (∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))))
                  =
                (1 - (1 - 1 / ρ.val) ^ (-(n + 1 : ℤ)))
                  + (1 - (1 - 1 / (pairedZero ρ).val) ^ (-(n + 1 : ℤ))) := by
              simpa [S] using
                (Finset.sum_pair
                  (f := fun x : ℂ => (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))))
                  (a := ρ.val) (b := (pairedZero ρ).val) hne)
            simpa [liPairedSummand, liSummand, add_comm] using hsum_pair
end LiCriterion
