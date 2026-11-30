-- Prove2me | solution 1 for Hadamard.jensen_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:40.228699+00:00
-- url     : https://prove2.me/submissions/98250b02-9a03-4089-a239-c96d4aba79cd

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_5e.hex_b7.Thm_Hadamard_circleAverage_log_norm_of_hasLog
import Theorems.hex_60.hex_ce.Thm_Hadamard_blaschke_on_sphere_norm_one
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (_h_holo : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    (_h_nozeros_boundary : ∀ z : ℂ, ‖z‖ = R → f z ≠ 0)
    (h_nonzero_0 : f 0 ≠ 0)
    (zeros : Finset ℂ) (h_zeros : ∀ a ∈ zeros, f a = 0 ∧ ‖a‖ < R)
      -- Existence of a holomorphic logarithm for the modified function F on the closed disk
      (h_logF : ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) ∧
        (∀ z : ℂ, ‖z‖ ≤ R →
          (f z) * (∏ a ∈ zeros, ((R : ℂ)^2 - (conj a) * z) / ((R : ℂ) * (z - a)))
            = Complex.exp (g z))) :
  Real.log ‖f 0‖ =
    -∑ a ∈ zeros, Real.log (R / ‖a‖) +
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R :=
by
  classical
  -- Define the Blaschke product B and the modified function F
  let factor : ℂ → ℂ → ℂ := fun a z => ((R : ℂ)^2 - (conj a) * z) / ((R : ℂ) * (z - a))
  let B : ℂ → ℂ := fun z => ∏ a ∈ zeros, factor a z
  let F : ℂ → ℂ := fun z => f z * B z
  -- Step 1: Circle averages of log norms of f and F coincide (since |B| = 1 on the circle)
  have h_avg_eq :
      Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R
        = Real.circleAverage (fun z : ℂ => Real.log ‖F z‖) 0 R := by
    -- Prove pointwise on the circle: log ‖F(z)‖ = log ‖f(z)‖
    have h_on_sphere :
        Set.EqOn (fun z : ℂ => Real.log ‖F z‖) (fun z : ℂ => Real.log ‖f z‖)
          (Metric.sphere (0 : ℂ) R) := by
      intro z hz
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      -- Each factor has norm 1 by the Blaschke lemma
      have hnorm_prod : ‖B z‖ = 1 := by
        classical
        have hzeros_interior : ∀ a ∈ zeros, ‖a‖ < R := fun a ha => (h_zeros a ha).2
        -- Work with the explicit product form and induct, carrying the interior hypothesis.
        have hP :
            ∀ s : Finset ℂ, (∀ a ∈ s, ‖a‖ < R) → ‖∏ a ∈ s, factor a z‖ = 1 := by
          intro s
          classical
          refine Finset.induction_on s ?base ?step
          · intro _
            simp
          · intro a s ha_notin hIH hs'
            have ha_interior : ‖a‖ < R := hs' a (by simp)
            have hs_interior : ∀ b ∈ s, ‖b‖ < R := by
              intro b hb
              exact hs' b (by simp [hb])
            have hfac : ‖factor a z‖ = 1 := by
              simpa [factor] using blaschke_on_sphere_norm_one a z R hzR ha_interior
            have hIH' : ‖∏ b ∈ s, factor b z‖ = 1 := hIH hs_interior
            simp [Finset.prod_insert ha_notin, hfac, hIH']
        -- Apply the generic statement to `zeros`.
        simpa [B] using (hP zeros hzeros_interior)
      -- `‖F z‖ = ‖f z‖ * ‖B z‖ = ‖f z‖`.
      have hnorm : ‖F z‖ = ‖f z‖ := by
        simp [F, hnorm_prod]
      simp [hnorm]
    -- Apply circle average congruence on the sphere
    have h_on_sphere' :
        Set.EqOn (fun z : ℂ => Real.log ‖F z‖) (fun z : ℂ => Real.log ‖f z‖)
          (Metric.sphere (0 : ℂ) |R|) := by
      simpa [abs_of_pos hR] using h_on_sphere
    simpa using (Real.circleAverage_congr_sphere (c := (0 : ℂ)) (R := R) h_on_sphere').symm
  -- Step 2: Evaluate F at 0 in norm: ‖F(0)‖ = ‖f(0)‖ * ∏ (R/‖a‖)
  have hF0 : Real.log ‖F 0‖ = Real.log ‖f 0‖ + ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
    -- Compute each factor at 0: factor a 0 = R^2 / (R * (0 - a)) = - R / a, so norm is R/‖a‖.
    have : B 0 = ∏ a ∈ zeros, (-(R : ℂ) / a) := by
      refine Finset.prod_congr rfl ?_
      intro a ha
      have hR0 : (R : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hR)
      -- `factor a 0 = (R^2)/(R*(0-a)) = -R/a`.
      by_cases ha0 : a = 0
      · subst ha0
        simp [factor]
      · -- clear denominators
        -- After simplification, this is a one-shot `field_simp`.
        simp [factor]
        field_simp [hR0, ha0]
    have hzero_ne : ∀ a ∈ zeros, a ≠ 0 := by
      intro a ha h0
      have : f 0 = 0 := by
        have hz := (h_zeros a ha).1
        simpa [h0] using hz
      exact h_nonzero_0 this
    have hnormB : Real.log ‖B 0‖ = ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
      have hB0norm : ‖B 0‖ = ∏ a ∈ zeros, (R / ‖a‖) := by
        calc
          ‖B 0‖ = ‖∏ a ∈ zeros, (-(R : ℂ) / a)‖ := by simp [this]
          _ = ∏ a ∈ zeros, ‖-(R : ℂ) / a‖ := by
                exact norm_prod (s := zeros) (f := fun a => (-(R : ℂ) / a))
          _ = ∏ a ∈ zeros, (R / ‖a‖) := by
                refine Finset.prod_congr rfl ?_
                intro a ha
                simp [abs_of_pos hR]
      have hne : ∀ a ∈ zeros, (R / ‖a‖) ≠ 0 := by
        intro a ha
        have ha0 : a ≠ 0 := hzero_ne a ha
        have hnorm : ‖a‖ ≠ 0 := by
          exact norm_ne_zero_iff.2 ha0
        exact div_ne_zero (ne_of_gt hR) hnorm
      calc
        Real.log ‖B 0‖ = Real.log (∏ a ∈ zeros, (R / ‖a‖)) := by simp [hB0norm]
        _ = ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
              exact Real.log_prod (s := zeros) (f := fun a => (R / ‖a‖)) hne
    have hf0 : ‖f 0‖ ≠ 0 := by
      simpa using (norm_ne_zero_iff.2 h_nonzero_0)
    have hB0 : ‖B 0‖ ≠ 0 := by
      -- `B 0` is a product of nonzero terms since `0 ∉ zeros`.
      have hne : ∀ a ∈ zeros, (-(R : ℂ) / a) ≠ 0 := by
        intro a ha
        have ha0 : a ≠ 0 := hzero_ne a ha
        exact div_ne_zero (by
          have : (R : ℂ) ≠ 0 := by
            exact_mod_cast (ne_of_gt hR)
          simpa using this) (by simpa using ha0)
      have : B 0 ≠ 0 := by
        -- use `this : B 0 = ∏ ...` and `Finset.prod_ne_zero_iff`
        have hprod : (∏ a ∈ zeros, (-(R : ℂ) / a)) ≠ 0 := by
          exact Finset.prod_ne_zero_iff.2 hne
        simpa [this] using hprod
      exact norm_ne_zero_iff.2 this
    calc
      Real.log ‖F 0‖ = Real.log (‖f 0‖ * ‖B 0‖) := by simp [F]
      _ = Real.log ‖f 0‖ + Real.log ‖B 0‖ := by
            simpa using (Real.log_mul hf0 hB0)
      _ = Real.log ‖f 0‖ + ∑ a ∈ zeros, Real.log (R / ‖a‖) := by simp [hnormB]
  -- Step 3: Apply the zero-free average identity to F using the provided logarithm
  rcases h_logF with ⟨gF, hgF, hFexp⟩
  have havgF :
      Real.circleAverage (fun z : ℂ => Real.log ‖F z‖) 0 R = Real.log ‖F 0‖ := by
    refine (circleAverage_log_norm_of_hasLog F gF R hR hgF ?_)
    intro z hz
    simpa [F, B, factor] using hFexp z hz
  -- Step 4: Combine steps to finish Jensen's formula
  calc
    Real.log ‖f 0‖
        = Real.log ‖F 0‖ - ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
          linarith [hF0]
    _   = Real.circleAverage (fun z : ℂ => Real.log ‖F z‖) 0 R
            - ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
          simp [havgF]
    _   = Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R
            - ∑ a ∈ zeros, Real.log (R / ‖a‖) := by
          rw [← h_avg_eq]
    _   = -∑ a ∈ zeros, Real.log (R / ‖a‖)
            + Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R := by
          ring
end Hadamard
