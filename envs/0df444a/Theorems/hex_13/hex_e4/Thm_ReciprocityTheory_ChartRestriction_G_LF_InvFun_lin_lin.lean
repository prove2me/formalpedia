-- Prove2me | Theorems.hex_13.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_lin
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:56:54.099612+00:00
-- url     : https://prove2.me/theorems/13e456e9-49f6-5eaf-ad60-4b84b781bdbb
-- title:
--   Inv Fun: lin lin
-- statement:
--   The Inv Fun construction uses the lin lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L141-L145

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
variable [Fintype σ] [DecidableEq σ]

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_lin (A B : Matrix σ σ R) (f : σ → MvPowerSeries σ R) :
    lin A (lin B f) = lin (A * B) f := by sorry
