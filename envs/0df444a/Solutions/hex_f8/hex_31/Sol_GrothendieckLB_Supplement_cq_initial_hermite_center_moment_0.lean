-- Prove2me | solution 1 for GrothendieckLB.Supplement.cq_initial_hermite_center_moment_0
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:43:53.9217+00:00
-- url     : https://prove2.me/submissions/ffa8f150-3d8e-40ac-bebf-822e94a22b7f

import Theorems.hex_d9.hex_ef.Thm_GrothendieckLB_Supplement_cq_initial_hermite_transform_moment_0

open GrothendieckLB.Supplement

theorem solution :
    ∀ n < 377, let x := (CQHeadCertificate.first (2*n)).e0
      let y := (CQHeadArithmetic.sumCombinations (fun j => CQHeadArithmetic.scaleCombination
        (CQHeadCertificate.hc (2*n) j) (CQHeadCertificate.raw j)) (2*n+1)).e0
      x.lo+x.hi=y.lo+y.hi := by
  intro n hn
  have he := cq_initial_hermite_transform_moment_0 n hn
  exact congrArg (fun x : CQHeadArithmetic.Interval => x.lo + x.hi) he
