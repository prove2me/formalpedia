-- Prove2me | Theorems.hex_07.hex_9f.Thm_ChoresWMMS_lemma_3_domination
-- name    : ChoresWMMS.lemma_3_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:27:13.050997+00:00
-- url     : https://prove2.me/theorems/079f461f-7dd4-59f3-99c4-e9a795f22f40
-- title:
--   Lemma 3: domination among allocations and the optimal ratios $L_1(\alpha)$, $L_2(\alpha)$
-- statement:
--   This is the domination analysis in the proof of Lemma 3 (Section 6, p. 19), which reads the best approximation ratio of the hard instances off Tables 4 and 5.
--
--   Let $w_1=\alpha t$ and $w_2=t$ with $\alpha\ge1$ and $t>0$. For an allocation $(A_1,A_2)$ of instance $I_k$, write
--
--   $$
--   \rho(A)=\max\Big\{\frac{v_1(A_1)}{w_1},\frac{v_2(A_2)}{w_2}\Big\}.
--   $$
--
--   This is the unfairness ratio, which is also the approximation ratio since $\mathrm{WMMS}_i=w_i$. Number the allocations $1,\dots,8$ as in Tables 4 and 5.
--
--   **Instance $I_1$, $1\le\alpha\le\sqrt2+1$.**
--
--   1. The 6th and 7th allocations dominate the 8th: $\rho(A^{(6)}),\rho(A^{(7)})\le\rho(A^{(8)})$.
--   2. The 4th and 5th allocations dominate the 1st, 2nd and 3rd.
--   3. The best ratio among the remaining candidates is
--   $$
--   \min\{\rho(A^{(4)}),\rho(A^{(6)})\}=\min\Big\{1+\frac{w_2}{2w_1},\ \frac12+\frac{w_1}{2w_2}\Big\}=L_1(\alpha)=\begin{cases}\tfrac12+\tfrac\alpha2,&\alpha<\tfrac{\sqrt5+1}2,\\ 1+\tfrac1{2\alpha},&\text{otherwise.}\end{cases}
--   $$
--
--   **Instance $I_2$, $\alpha>\sqrt2+1$.**
--
--   1. Allocations 1, 2, 3 and 5 are dominated by allocations 4 and 7.
--   2. The best candidate ratio is
--   $$
--   \min\{\rho(A^{(6)}),\rho(A^{(4)})\}=\min\Big\{1+\frac{w_2}{w_1},\ \frac{w_1}{2w_2}\Big\}=L_2(\alpha)=\begin{cases}\tfrac\alpha2,&\alpha\le\sqrt3+1,\\ 1+\tfrac1\alpha,&\alpha>\sqrt3+1.\end{cases}
--   $$
--
--   **Formalization Note.** Allocations are maps `Fin 3 → Fin 2` (row 4 is `![1, 0, 0]`, i.e. $A_1=\{e_2,e_3\}$), and the instances are `lemma3I1 α t` and `lemma3I2 α t`. The breakpoint of $L_1$ is written $\alpha<(\sqrt5+1)/2$, as in the paper.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 19, proof of Lemma 3: 'Given 1 <= alpha <= sqrt2+1, the 6th and 7th allocations dominate the 8th allocation, and the 4th and 5th allocations dominate the 1st, 2nd, and 3rd allocations ... the best possible approximation ratio is min{1 + w2/(2w1), 1/2 + w1/(2w2)}' = L1(alpha); 'Since alpha > sqrt2+1, allocations 1, 2, 3, 5 are dominated by allocations 4 and 7. Accordingly, the best possible approximation is min{1 + w2/w1, w1/(2w2)}' = L2(alpha); Tables 4-5 (p. 20)

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

namespace ChoresWMMS

theorem lemma_3_domination (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (α ≤ Real.sqrt 2 + 1 →
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ≤ max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1) ∧
      min (max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) (max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) = min (1 + 1 / (2 * α)) (1 / 2 + α / 2) ∧
      min (max ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) (max ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I1 α t).w 0) ((lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I1 α t).w 1)) = (if α < (Real.sqrt 5 + 1) / 2 then 1 / 2 + α / 2 else 1 + 1 / (2 * α))) ∧
    (Real.sqrt 2 + 1 < α →
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      max ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ≤ max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1) ∧
      min (max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) (max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) = min (1 + 1 / α) (α / 2) ∧
      min (max ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) (max ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) / (lemma3I2 α t).w 0) ((lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) / (lemma3I2 α t).w 1)) = (if α ≤ Real.sqrt 3 + 1 then α / 2 else 1 + 1 / α)) := by sorry

end ChoresWMMS
