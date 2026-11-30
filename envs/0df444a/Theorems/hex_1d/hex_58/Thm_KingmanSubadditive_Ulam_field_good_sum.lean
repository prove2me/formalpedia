-- Prove2me | Theorems.hex_1d.hex_58.Thm_KingmanSubadditive_Ulam_field_good_sum
-- name    : KingmanSubadditive.Ulam.field_good_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:52.928129+00:00
-- url     : https://prove2.me/theorems/1d58b9a8-9018-55b0-9bd1-d985c970f8cb
-- title:
--   Good lattice configurations: chain length averages to $E\,l(\pi_n)$
-- statement:
--   Consider the Bernoulli($p$) field on the $W\times W$ grid. Call a configuration $\omega$ good if no two occupied cells share a row or a column, and write $L(\omega)$ for the longest chain of occupied cells (strictly increasing in both coordinates) and $|\omega|$ for the number of occupied cells. Then
--   $$E_{W,p}\big[L(\omega)\,\mathbf 1_{\omega\text{ good}}\big]=E_{W,p}\big[\,\overline l(|\omega|)\,\mathbf 1_{\omega\text{ good}}\big],\qquad \overline l(n)=\frac1{n!}\sum_{\sigma\in\mathcal S_n}l(\sigma).$$
--
--   Given its set of $n$ occupied rows and $n$ occupied columns, a good configuration is the graph of a permutation of $n$ elements, every permutation occurs exactly once, all such configurations have the same weight, and chains correspond to ascending sequences. So conditionally on being good with $n$ points the pattern is a uniform permutation; this is the de-Poissonisation step linking the lattice field to $\pi_n$.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem field_good_sum (W : ℕ) (p : ℝ) :
    fieldExp W p (fun ω => if IsGoodConfig ω then (fieldLIS ω : ℝ) else 0) =
      fieldExp W p (fun ω => if IsGoodConfig ω then avgLis (numOcc ω) else 0) := by sorry

end KingmanSubadditive.Ulam
