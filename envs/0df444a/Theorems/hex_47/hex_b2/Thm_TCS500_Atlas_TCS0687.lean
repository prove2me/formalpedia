-- Prove2me | Theorems.hex_47.hex_b2.Thm_TCS500_Atlas_TCS0687
-- name    : TCS500.Atlas.TCS0687
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:06.744165+00:00
-- url     : https://prove2.me/theorems/47b290a2-b193-5228-b4a7-6737d2d3d839
-- title:
--   Gap-entropy conjecture (TCS-0687)
-- statement:
--   Are there absolute constants $0<c\leq C<\infty$ such that, for every Gaussian best-arm instance $I$ defined below and every $0<\delta<1/10$,
--
--   $$
--   cH(I)\bigl(\log(1/\delta)+\operatorname{Ent}(I)\bigr)\leq L(I,\delta)\leq CH(I)\bigl(\log(1/\delta)+\operatorname{Ent}(I)\bigr)?
--   $$
--
--    Here $L$ is the order-oblivious instance-wise optimum over globally correct sampling algorithms, not the performance of one algorithm required to attain the bound on every instance.
--
--   An instance has $n\geq2$ independent arms with distributions $\mathcal N(\mu_i,1)$, unknown means $\mu_i\in[0,1]$, and a unique largest mean $\mu_*$ at index $*$. Each pull of arm $i$ reveals a fresh independent sample from its distribution. An adaptive sampling algorithm knows $n$ and $\delta$, chooses pulls using earlier samples and independent internal randomness, and eventually outputs an arm index. It is $\delta$-correct if on every valid instance it stops almost surely and outputs its unique best arm with probability at least $1-\delta$. Local computation is unrestricted; the resource is total number of pulls, and expectations include sampling noise and algorithmic randomness. Algorithms are measurable so that these probabilities and expectations are defined. Let $T_A(I)\in[0,\infty]$ be the expected number of pulls. If $S_n$ is the set of all permutations of arm labels and $\pi I$ is the corresponding relabeled instance, define $L(I,\delta)=\inf_A (1/n!)\sum_{\pi\in S_n}T_A(\pi I)$, where the infimum ranges over algorithms correct on every instance of the same Gaussian model. The infimum is taken separately for each $I,\delta$: an algorithm selected for favorable performance at I must nevertheless remain correct on all other instances. It need not attain the infimum. For each suboptimal arm, set $\Delta_i=\mu_*-\mu_i\in(0,1]$, and $H(I)=\sum_{i\ne *}\Delta_i^{-2}$. For integers $r\geq0$, set $G_r=\{i\ne *:2^{-(r+1)}<\Delta_i\leq2^{-r}\}$, $H_r=\sum_{i\in G_r}\Delta_i^{-2}$, and $p_r=H_r/H(I)$. The gap entropy is $\operatorname{Ent}(I)=\sum_{r:p_r>0}p_r\log(1/p_r)$, with natural logarithms. Only finitely many groups are nonempty. The constants in the conjecture are independent of n, all means, the number of gap scales and δ.
--
--   Give a complete Lean-checked proof of both uniform constant-factor bounds, or prove that no such universal pair of constants exists. A result only as δ tends to zero with the instance fixed, only for dyadic gaps or monotone algorithms, or an algorithm with an extra closest-gap term does not by itself prove the displayed claim about L. The recent claimed proof must meet the same mathematical and Lean-checking requirement.
-- source:
--   TCS-0687, Gap-entropy conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0687. Lijie Chen; Jian Li COLT / PMLR, Definitions 3.1 and 3.3, Conjectures 3.2 and 3.5. https://proceedings.mlr.press/v49/chen16b.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Continuous.lean (Atlas500.B.tcs0687).

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic

theorem TCS500.Atlas.TCS0687 :
    Atlas500.B.tcs0687 := by sorry
