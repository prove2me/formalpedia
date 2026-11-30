-- Prove2me | solution 1 for Auto.aux_scaledIteratedDeriv_le_maxUpTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:08.677219+00:00
-- url     : https://prove2.me/submissions/54c8f416-e759-45c2-be8c-f30121ec9e01

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d2.hex_8f.Thm_Auto_aux_hasCompactSupport_iteratedDeriv
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N n : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta)
    (hn : n ≤ N) (xi : ℝ) :
    (2 * Real.pi)⁻¹ ^ n * ‖iteratedDeriv n zeta xi‖ ≤
      aux_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu zeta u‖)) N := by
  have hcontNorm : Continuous (fun u : ℝ => ‖iteratedDeriv n zeta u‖) :=
    (hzeta.continuous_iteratedDeriv n (by exact_mod_cast hn)).norm
  have hbounded : BddAbove (Set.range fun u : ℝ => ‖iteratedDeriv n zeta u‖) :=
    hcontNorm.bddAbove_range_of_hasCompactSupport
      (aux_hasCompactSupport_iteratedDeriv zeta hzetaSupport n).norm
  have hpoint : ‖iteratedDeriv n zeta xi‖ ≤
      sSup (Set.range fun u : ℝ => ‖iteratedDeriv n zeta u‖) :=
    le_csSup hbounded (Set.mem_range_self xi)
  calc
    (2 * Real.pi)⁻¹ ^ n * ‖iteratedDeriv n zeta xi‖ ≤
        (2 * Real.pi)⁻¹ ^ n *
          sSup (Set.range fun u : ℝ => ‖iteratedDeriv n zeta u‖) :=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ ≤ aux_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu zeta u‖)) N :=
      aux_le_maxUpTo
        (fun nu => (2 * Real.pi)⁻¹ ^ nu *
          sSup (Set.range fun u : ℝ => ‖iteratedDeriv nu zeta u‖)) hn
end Auto
