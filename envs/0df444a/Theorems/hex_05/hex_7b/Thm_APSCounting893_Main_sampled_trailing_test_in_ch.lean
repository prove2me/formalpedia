-- Prove2me | Theorems.hex_05.hex_7b.Thm_APSCounting893_Main_sampled_trailing_test_in_ch
-- name    : APSCounting893.Main.sampled_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:33:01.466027+00:00
-- url     : https://prove2.me/theorems/057b5489-ba8b-51da-8ad7-f49557746f81
-- title:
--   A total CH oracle for the actual sampled trailing-coefficient test
-- statement:
--   There is one total language $L$ in a fixed level of the Counting Hierarchy such that, for every valid reduced rational circuit $I$ and every integer sample $\theta$,
--
--   $$
--   L(\operatorname{encode}(I,\theta))
--   \iff (\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_\epsilon R_\theta)(0)=0.
--   $$
--
--   Here $R_\theta$ is the actual normalized homogeneous resultant. No geometric success promise or restriction to the sampling grid is imposed on $\theta$. The same language works for all circuits and all sample lengths. Its answers on words that encode no reduced circuit and sample are unrestricted.
--
--   This is the uniform oracle used in the proof of Theorem 1.3 after input reduction, combining Theorem 6.4, Lemma 6.5 and Remark 6.3.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.3 and Theorem 6.4, printed pp. 25–26; Lemma 6.5 and proof of Theorem 1.3, printed p. 26, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false

theorem APSCounting893.Main.sampled_trailing_test_in_ch :
    ∃ L : APSCounting893.Main.Language, APSCounting893.Main.InCountingHierarchy L ∧
      ∀ (I : APSCounting893.Main.ReducedCircuit) (theta : APSCounting893.Main.SampleTuple I),
        L (APSCounting893.Main.encodeSample I theta) ↔
          MvPolynomial.eval (fun _ => (0 : ℚ))
            (APSCounting893.Main.nestedTrailing [0,1,2]
              (APSCounting893.Main.rationalSampledResultant I theta)) = 0 := by sorry
