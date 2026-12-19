-- Prove2me | Theorems.hex_2f.hex_0b.Thm_ChoresWMMS_lemma_3_wmms_values
-- name    : ChoresWMMS.lemma_3_wmms_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:35:46.485486+00:00
-- url     : https://prove2.me/theorems/2f0bd0fd-5fbb-5a73-9e39-c613c3a915ea
-- title:
--   Lemma 3: $\mathrm{WMMS}_1=w_1$, $\mathrm{WMMS}_2=w_2$ in $I_1$ and $I_2$ for all $\alpha\ge1$
-- statement:
--   This is the step "A direct calculation gives $\mathrm{WMMS}_1=w_1$ and $\mathrm{WMMS}_2=w_2$" for the two hard instances in the proof of Lemma 3 (Section 6, p. 19).
--
--   Let $w_1=\alpha t$ and $w_2=t$ with $\alpha\ge1$ and $t>0$. Consider instance $I_1$ (Table 2) and instance $I_2$ (Table 3). Both are valid instances (positive weights, non-negative costs), and in each of them
--
--   $$
--   \mathrm{WMMS}_1=w_1,\qquad \mathrm{WMMS}_2=w_2 .
--   $$
--
--   The paper uses $I_1$ only for $\alpha\le\sqrt2+1$ and $I_2$ only for $\alpha>\sqrt2+1$, but both identities hold for every $\alpha\ge1$. As a result, the approximation ratio of an allocation in these instances equals its unfairness ratio $\max\{v_1(A_1)/w_1,v_2(A_2)/w_2\}$, which is what Tables 4 and 5 tabulate.
--
--   **Formalization Note.** The instances are `lemma3I1 α t` and `lemma3I2 α t`, with agent `0` $=a_1$ and items `0, 1, 2` $=e_1,e_2,e_3$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 19, proof of Lemma 3: 'A direct calculation gives WMMS_1 = w_1 and WMMS_2 = w_2' (instance I1, Table 2) and 'WMMS_1 = w_1, WMMS_2 = w_2' (instance I2, Table 3)

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

namespace ChoresWMMS

theorem lemma_3_wmms_values (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (lemma3I1 α t).Valid ∧ WMMS (lemma3I1 α t) 0 = α * t ∧ WMMS (lemma3I1 α t) 1 = t ∧
    (lemma3I2 α t).Valid ∧ WMMS (lemma3I2 α t) 0 = α * t ∧ WMMS (lemma3I2 α t) 1 = t := by sorry

end ChoresWMMS
