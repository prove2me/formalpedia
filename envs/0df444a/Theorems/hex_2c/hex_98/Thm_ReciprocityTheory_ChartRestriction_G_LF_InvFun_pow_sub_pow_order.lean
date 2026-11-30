-- Prove2me | Theorems.hex_2c.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_pow_sub_pow_order
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.pow_sub_pow_order
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:00.384098+00:00
-- url     : https://prove2.me/theorems/2c9840ff-6113-56e2-bf13-63af2760ca9b
-- title:
--   Inv Fun: pow sub pow order
-- statement:
--   The Inv Fun construction uses the pow sub pow order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L11-L34

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.pow_sub_pow_order (x y : MvPowerSeries σ R) (k : ℕ∞) (hxy : k ≤ (x - y).order)
    (hx : 1 ≤ x.order) (hy : 1 ≤ y.order) (n : ℕ) :
    k + n ≤ (x ^ n - y ^ n).order + 1 := by sorry
