-- Prove2me | solution 1 for GrothendieckLB.Supplement.cq_initial_hermite_center_moment_2
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:46:21.886504+00:00
-- url     : https://prove2.me/submissions/fa7934a9-1e3a-44a0-8646-e93e9a8c1abe

import Theorems.hex_66.hex_11.Thm_GrothendieckLB_Supplement_cq_initial_hermite_transform_moment_2

open GrothendieckLB.Supplement

theorem solution :
    ∀ n < 377, let x := (CQHeadCertificate.first (2*n)).e2
      let y := (CQHeadArithmetic.sumCombinations (fun j => CQHeadArithmetic.scaleCombination
        (CQHeadCertificate.hc (2*n) j) (CQHeadCertificate.raw j)) (2*n+1)).e2
      x.lo+x.hi=y.lo+y.hi := by
  intro n hn
  have he := cq_initial_hermite_transform_moment_2 n hn
  exact congrArg (fun x : CQHeadArithmetic.Interval => x.lo + x.hi) he
