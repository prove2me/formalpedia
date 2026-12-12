-- Prove2me | solution 1 for ExPostPrivacy.tilt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:42.17851+00:00
-- url     : https://prove2.me/submissions/d320fc73-3302-4fa2-aa84-c5b966d53ea9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_17.hex_bd.Thm_ExPostPrivacy_likelihood
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) (r : ℝ) :
    (s.law μ a).withDensity (fun y => ENNReal.ofReal (Real.exp
      (r * driftLoss (g.t y.1) (a-b) (y.2 y.1 - a) -
       r * (r+1) * square (a-b) / (2 * g.t y.1)))) =
      s.law μ (a + r • (a-b)) := by
  let v := a + r • (a-b)
  have hp : IsProbabilityMeasure μ := hm.1
  have : IsFiniteMeasure (s.law μ a) := by unfold Stop.law shifted; infer_instance
  have : IsFiniteMeasure (s.law μ v) := by unfold Stop.law shifted; infer_instance
  have h := likelihood g μ hm s v a
  refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ h.1)
  have he := likelihood g μ hm s a v
  filter_upwards [he.1.ae_le h.2] with y hy
  rw [hy]
  have hv : v - a = r • (a-b) := by simp [v]
  have hz : y.2 y.1 - v = y.2 y.1 - a - r • (a-b) := by simp only [v, sub_sub]
  rw [hv,hz]
  have mulSq (w : Vec d) : square (r • w) = r^2 * square w := by
    simp only [square, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have dot (w z : Vec d) :
      ∑ i, (r • w) i * (z - r • w) i =
        r * (∑ i, w i * z i) - r^2 * square w := by
    simp only [square, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold driftLoss
  rw [mulSq,dot]
  congr 2
  ring
