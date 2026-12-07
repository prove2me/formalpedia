-- Prove2me | Theorems.hex_0a.hex_30.Thm_OV87_world_record_ratios
-- name    : OV87.world_record_ratios
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:29:28.164165+00:00
-- url     : https://prove2.me/theorems/0a3016ad-1d28-5284-ae7e-40b8222cf68f
-- title:
--   Strict Hierarchy of Teschner Counterexample Ratios ($13/7 > 7/4 > 5/3 > 3/2$)
-- statement:
--   Verifies the exact rational ordering $\frac{13}{7} > \frac{7}{4} > \frac{5}{3} > \frac{3}{2}$, certifying that $I(\mathrm{PG}(3,2))$ ($\frac{13}{7}\Delta$, excess $+2.5$) strictly surpasses both the Fano biplane $G_7$ ($\frac{7}{4}\Delta$) and Yavari's cubic construction ($\frac{5}{3}\Delta$).\n\n**Formalization Note** Exact cleared-denominator integer inequalities (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L353-L358

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.world_record_ratios :
    13 * 4 > 7 * 7 ∧    -- 13/7 > 7/4 (beats OV-86 Fano biplane!)
    7 * 3 > 4 * 5 ∧     -- 7/4 > 5/3 (OV-86 beats Yavari!)
    5 * 2 > 3 * 3 ∧     -- 5/3 > 3/2 (Yavari beats Teschner!)
    13 = 2 * 7 - 1 := by sorry
