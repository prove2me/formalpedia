-- Prove2me | Theorems.hex_38.hex_72.Thm_OnlineListLabeling_theorem14_denseBound
-- name    : OnlineListLabeling.theorem14_denseBound
-- status  : Disproved
-- author  : @ajhconway
-- created : 2026-12-03T19:37:22.354614+00:00
-- url     : https://prove2.me/theorems/38728f8b-7b0e-5a14-b949-04571213037d
-- title:
--   Theorem 14 — corrected shifted Zeno upper bound
-- statement:
--   Fix an array of $m$ slots and a spare fraction $0<\varepsilon<1$. The number of stored elements $n$ varies subject to $m\ge(1+\varepsilon)n$. The shifted Zeno embedding has expected relabeling cost $O(\varepsilon^{-1}\log^{3/2}m)$ per legal insertion or deletion.
--
--   ### The virtual-size comparison
--
--   When the physical array holds $n$ items, the virtual array holds $m+n$ items in $2m$ slots. It satisfies $2m\ge(1+\eta)(m+n)$ with $\eta=\varepsilon/(2+\varepsilon)$, and $\eta^{-1}\le3/\varepsilon$. A fixed real rank shifts uniformly over $m+1$ legal virtual ranks. There are at most $2m$ legal virtual ranks, so the shifted average is at most twice the uniform average over all legal virtual ranks. The random-rank cost bound applies at the virtual occupancy. Since $m\le m+n\le2m$, the logarithm is $O(\log m)$ for $m\ge2$. If $m\le n^K$ for a fixed $K$, then $\log m\le K\log n$, recovering the printed rate in polynomial space and the linear-space bound of Corollary 15. The phase estimate in Corollary 16 uses $\log m$, and Theorem 29 uses Corollary 15. [Paper, §§5.2–5.3 and 7](https://arxiv.org/pdf/2203.02763v3#page=13)
--
--   ### Counterexample with unrestricted capacity
--
--   For the full-array construction with the floor-based even spacing in the draft, the printed $\log^{3/2}n$ rate fails. Fix $\varepsilon=1/2$, put $m=2^{n^4}$, and insert at the middle rank $r=\lfloor n/2\rfloor$ among $n$ existing real elements, using zero-based ranks. The expected number of real survivors changing slots is $\Omega(n)$. This counts only endpoint changes, so it also lower-bounds any cost that charges intermediate moves.
--
--   At either endpoint, write $N\in\{m+n,m+n+1\}$ for the virtual occupancy. The virtual spare fraction parameter is $1/5$. At depth $i$, put $x=N/2^i$. The normalized subproblem density lies in $[0.9,1.1]$ because a split changes it by at most $2\alpha/\sqrt{\log N}\le\alpha$, where $\alpha$ is the parent margin. A split needs at least five integer candidates in an interval of radius at most $x/(10\sqrt{\log N})$. Thus $x\ge20\sqrt{\log N}$ at a split, and each child has at least $0.35x\ge7\sqrt{\log N}$ elements. The root also exceeds this size. Consequently there are $O(N/\sqrt{\log N})$ leaf boundaries. The old and new tree each have a marginal law independent of the shift $q$, since restricting a uniform priority ordering leaves a uniform relative order. For any realization of either tree, its consecutive block of real ranks crosses a boundary for at most $O(nN/\sqrt{\log N})$ choices of $q$. Each real block is therefore contained in a single leaf at its respective endpoint with probability $1-O(n/\sqrt{\log m})$ for the joint event.
--
--   On that event write the old and new virtual slots as $\lfloor X_i\rfloor$ and $\lfloor Y_j\rfloor$, where $X_i$ and $Y_j$ are affine functions of the real ranks. Cropping subtracts the same $q$ from both, and the $q$ leading dummies ensure every retained slot is at least $q$. The power-of-two width $2m$ halves exactly at every split, since the condition $N/2^i\ge20\sqrt{\log N}$ forces $2^i<2m$. A leaf's slope is its width divided by its element count, so the new slope $b$ is at least $2m/[1.1(m+n+1)]\ge1.8$ for sufficiently large $n$.
--
--   Let $t=\lfloor n/100\rfloor$ and suppose fewer than $t/2$ survivors move. There are unmoved ranks in the first $t$ positions and in the $t$ positions just before $r$. At these ranks $D(i)=Y_i-X_i$ lies in $(-1,1)$, so $D$ has slope of absolute value at most $5/n$. There is also an unmoved rank $j$ in the $t$ positions at or after $r$. Its new rank is $j+1$, so $D(j)+b<1$ and $D(j)<-0.8$. Thus $D(i)<-0.7$ throughout the $t$ positions just before $r$. Every unmoved rank in that window must have old fractional part $\{X_i\}>2/3$ for its floor to agree with the new floor.
--
--   Across a whole old leaf of $s$ ranks and integer width $w$, the fractional parts of $iw/s$ are equally spaced residues, repeated uniformly. At most a third exceed $2/3$. Since $q$ is uniform and independent of the old tree law, for any given real rank the probability of such a fractional part is at most $(m+n)/(3(m+1))$. By Markov's inequality the chance that more than half of the $t$ old window ranks have this property is at most $2(m+n)/(3(m+1))$. Combining this with the leaf-boundary probability leaves a probability bounded away from zero of at least $t/2$ moves. Hence the expected cost is $\Omega(n)$ for this fixed middle rank and constant spare fraction.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 14, Theorem 14. https://arxiv.org/pdf/2203.02763v3#page=15

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

theorem theorem14_denseBound :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m := by sorry

end OnlineListLabeling
