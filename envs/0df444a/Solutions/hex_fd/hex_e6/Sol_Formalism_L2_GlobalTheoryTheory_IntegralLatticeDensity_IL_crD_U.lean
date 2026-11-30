-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_U
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:03:33.288264+00:00
-- url     : https://prove2.me/submissions/1764a37a-6168-4d94-b2e5-ee5bc524cace

import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
open MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped ENNReal Function

namespace Aux
variable {D : D7} {N N' : ℕ}
theorem hf_cont_left (T : Tor D) (w : VC D N N') : Continuous fun z : VC D N N' => Hf D T z w := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  refine Continuous.div_const (continuous_finsetSum _ (fun t _ => continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_)))) _
  have hc : Continuous fun z : VC D N N' => z t i j := by fun_prop
  exact hc.mul continuous_const

theorem u_cont (T : Tor D) {G : VC D N N' → ℂ} (hG : Continuous G) (x : VC D N N') : Continuous (U D T x G) := by
  unfold Formalism.MainNotions.TaylorLogMetric.U
  refine (hG.comp (continuous_id.add continuous_const)).mul (Complex.continuous_exp.comp ?_)
  exact (continuous_const.mul (hf_cont_left T x)).sub continuous_const

theorem hf_add_left (T : Tor D) (a b w : VC D N N') : Hf D T (a + b) w = Hf D T a w + Hf D T b w := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem hf_sym (T : Tor D) (a b : VC D N N') : Hf D T b a = starRingEnd ℂ (Hf D T a b) := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  rw [map_div₀, Complex.conj_ofReal]
  congr 1
  simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]

theorem exp_mc (w : ℂ) : Complex.exp w * starRingEnd ℂ (Complex.exp w) = ((Real.exp (2 * w.re) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.add_conj, ← Complex.ofReal_exp]

theorem hf_re_add (T : Tor D) (z y : VC D N N') :
    (Hf D T (z + y) (z + y)).re = (Hf D T z z).re + 2 * (Hf D T z y).re + (Hf D T y y).re := by
  have r : ∀ a b c : VC D N N', Hf D T a (b + c) = Hf D T a b + Hf D T a c := by
    intro a b c
    rw [hf_sym T (b + c) a, hf_add_left, map_add, ← hf_sym, ← hf_sym]
  rw [hf_add_left, r, r, hf_sym T z y]
  simp only [Complex.add_re, Complex.conj_re]
  ring
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
theorem _root_.solution (T : Tor D) (A B : VC D N N' → ℂ) (y z : VC D N N') :
    crD T (U D T y A) (U D T y B) z = crD T A B (z + y)  := by
  unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD Formalism.MainNotions.TaylorLogMetric.U
  rw [map_mul]
  set w : ℂ := -(Real.pi : ℂ) * Hf D T z y - (Real.pi : ℂ) * Hf D T y y / 2 with hw
  have e : A (z + y) * Complex.exp w * (starRingEnd ℂ (B (z + y)) * starRingEnd ℂ (Complex.exp w))
      = A (z + y) * starRingEnd ℂ (B (z + y)) * (Complex.exp w * starRingEnd ℂ (Complex.exp w)) := by ring
  rw [e, Aux.exp_mc, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  have hre : w.re = -Real.pi * (Hf D T z y).re - Real.pi * (Hf D T y y).re / 2 := by
    rw [hw]
    simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
  rw [hre, Aux.hf_re_add]
  ring

