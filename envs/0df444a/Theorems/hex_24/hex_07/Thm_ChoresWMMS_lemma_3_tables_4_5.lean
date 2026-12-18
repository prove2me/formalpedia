-- Prove2me | Theorems.hex_24.hex_07.Thm_ChoresWMMS_lemma_3_tables_4_5
-- name    : ChoresWMMS.lemma_3_tables_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:15:12.679107+00:00
-- url     : https://prove2.me/theorems/2407883d-6cc6-53cd-babb-dc98a232d8ec
-- title:
--   Lemma 3: Tables 4 and 5 (costs of all allocations of $I_1$ and $I_2$)
-- statement:
--   These are Tables 4 and 5 of Section 6 (p. 20): the bundle costs in every allocation of the two hard instances of Lemma 3.
--
--   Let $w_1=\alpha t$ and $w_2=t$. In instance $I_1$ (Table 2), agent $a_1$ pays $w_1,\tfrac{w_2}2,\tfrac{w_2}2$ for $e_1,e_2,e_3$, and agent $a_2$ pays $\tfrac{w_1+w_2}2,w_2,\tfrac{w_1-w_2}2$. In instance $I_2$ (Table 3), $a_1$ pays $w_1,0,w_2$ and $a_2$ pays $\tfrac{w_1}2,w_2,\tfrac{w_1}2$. For the eight allocations $(A_1,A_2)$ of $\{e_1,e_2,e_3\}$, the costs $v_1(A_1)$ and $v_2(A_2)$ are:
--
--   | ID | $A_1$ | $A_2$ | $I_1$: $v_1(A_1)$ | $I_1$: $v_2(A_2)$ | $I_2$: $v_1(A_1)$ | $I_2$: $v_2(A_2)$ |
--   |---|---|---|---|---|---|---|
--   | 1 | $\emptyset$ | $\{e_1,e_2,e_3\}$ | $0$ | $w_1+w_2$ | $0$ | $w_1+w_2$ |
--   | 2 | $\{e_3\}$ | $\{e_1,e_2\}$ | $0.5w_2$ | $0.5w_1+1.5w_2$ | $w_2$ | $0.5w_1+w_2$ |
--   | 3 | $\{e_2\}$ | $\{e_1,e_3\}$ | $0.5w_2$ | $w_1$ | $0$ | $w_1$ |
--   | 4 | $\{e_2,e_3\}$ | $\{e_1\}$ | $w_2$ | $0.5w_1+0.5w_2$ | $w_2$ | $0.5w_1$ |
--   | 5 | $\{e_1\}$ | $\{e_2,e_3\}$ | $w_1$ | $0.5w_1+0.5w_2$ | $w_1$ | $0.5w_1+w_2$ |
--   | 6 | $\{e_1,e_3\}$ | $\{e_2\}$ | $w_1+0.5w_2$ | $w_2$ | $w_1+w_2$ | $w_2$ |
--   | 7 | $\{e_1,e_2\}$ | $\{e_3\}$ | $w_1+0.5w_2$ | $0.5w_1-0.5w_2$ | $w_1$ | $0.5w_1$ |
--   | 8 | $\{e_1,e_2,e_3\}$ | $\emptyset$ | $w_1+w_2$ | $0$ | $w_1+w_2$ | $0$ |
--
--   All entries agree with the paper's tables. These are the values from which the paper reads off the optimal ratios $L_1(\alpha)$ and $L_2(\alpha)$.
--
--   **Formalization Note.** An allocation is a map `Fin 3 → Fin 2` sending each item to its owner; for example row 2 is `![1, 1, 0]`. The instances are `lemma3I1 α t` and `lemma3I2 α t`, and agent index `0` is $a_1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 20, Table 4 (all possible allocations in I1) and Table 5 (all possible allocations in I2)

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

namespace ChoresWMMS

theorem lemma_3_tables_4_5 (α t : ℝ) :
    (((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) = α * t + t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) = t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + 3 * t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) = t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) = α * t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) = α * t / 2 + t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) = α * t + t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) = t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) = α * t + t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) = α * t / 2 - t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) = 0)) ∧
    (((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) = α * t + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) = α * t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) = α * t / 2) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) = α * t / 2 + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) = t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) = α * t / 2) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) = 0)) := by sorry

end ChoresWMMS
