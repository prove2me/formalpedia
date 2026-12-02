-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:17.509872+00:00
-- url     : https://prove2.me/submissions/195289b1-4f3a-491a-b862-26f5b6c87ca2

import Theorems.hex_ee.hex_c4.Thm_GIGnBounds_Tail_lemma_14_coupling
import Theorems.hex_3b.hex_6e.Thm_GIGnBounds_Tail_lemma_14_reversal

open MeasureTheory ProbabilityTheory

open GIGnBounds.Tail in
theorem solution (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    (queueMeasure m μA μS (resInit m μA μS)).real {ω | x ≤ (queueLength ω t : ℝ) - m} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} :=
  (lemma_14_coupling m hm μA μS hA hS Ω P F t x ht hx).trans
    (lemma_14_reversal m hm μA μS hA hS Ω P F t x ht hx)
