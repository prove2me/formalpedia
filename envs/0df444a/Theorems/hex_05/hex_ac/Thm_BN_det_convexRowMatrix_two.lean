-- Prove2me | Theorems.hex_05.hex_ac.Thm_BN_det_convexRowMatrix_two
-- name    : BN.det_convexRowMatrix_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:55.043173+00:00
-- url     : https://prove2.me/theorems/05ac10a9-f42f-5d09-8a7d-98f3e340cabe
-- title:
--   BN: det convex Row Matrix two
-- statement:
--   The BN construction uses the det convex Row Matrix two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L134-L156
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L134-L156

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.det_convexRowMatrix_two
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) {J : Fin 2 → Fin 3}
    (hJ : StrictMono J) :
    0 ≤ (row3Pair (f := f) t u J).det := by sorry
