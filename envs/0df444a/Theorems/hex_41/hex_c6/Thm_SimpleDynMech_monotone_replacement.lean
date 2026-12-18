-- Prove2me | Theorems.hex_41.hex_c6.Thm_SimpleDynMech_monotone_replacement
-- name    : SimpleDynMech.monotone_replacement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:05:55.980477+00:00
-- url     : https://prove2.me/theorems/41c6b94c-0bea-5d25-96c9-7140eaf1a527
-- title:
--   Monotone replacement of an incentive-compatible mechanism
-- statement:
--   For every anonymous, measurable, incentive-compatible mechanism satisfying voluntary participation, there exists another such mechanism with allocations nondecreasing in value in each period. Writing $R$ for revenue and $S$ for total sales, the replacement satisfies
--   $$R(\bar M)\ge R(M),\qquad S(\bar M)\le S(M).$$
--   This permits optimization over monotone allocation rules even when successive discount factors coincide.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, Lemma 3, pp. 13–15 and Section 4, pp. 18–21.

import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
open SimpleDynMech Set

theorem SimpleDynMech.monotone_replacement (m : Market) :
∀ M : Mechanism m, IsAEMeasurableMech M → IsIC M → IsVP M →
      ∃ Mbar : Mechanism m, IsAEMeasurableMech Mbar ∧ IsIC Mbar ∧ IsVP Mbar ∧
        (∀ t < m.T, MonotoneOn (Mbar.r t) (Icc (0 : ℝ) 1)) ∧
        revenue M ≤ revenue Mbar ∧ sold Mbar ≤ sold M := by sorry
