-- Prove2me | solution 1 for HKOT23.GKKT.hasSum_integral_exp
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:12.846538+00:00
-- url     : https://prove2.me/submissions/4c26c353-0bd7-4519-8dae-2596c9749e18

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ)
    (he : Integrable (fun ω => Real.exp |t*Y ω|) μ) :
    HasSum (fun n : ℕ => ∫ ω, (t*Y ω)^n/(n.factorial:ℝ) ∂μ)
      (∫ ω, Real.exp (t*Y ω) ∂μ) := by
  have hs (x : ℝ) : HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  apply hasSum_integral_of_dominated_convergence
    (fun n ω => |t*Y ω|^n/(n.factorial:ℝ))
  · intro n
    exact (((hY.const_mul t).pow_const n).div_const _).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall (fun ω => by simp [Real.norm_eq_abs])
  · exact Filter.Eventually.of_forall (fun ω => (hs |t*Y ω|).summable)
  · simpa only [(hs _).tsum_eq] using he
  · exact Filter.Eventually.of_forall (fun ω => hs (t*Y ω))
