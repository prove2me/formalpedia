-- Prove2me | Theorems.hex_1f.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_lin
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:56:59.891747+00:00
-- url     : https://prove2.me/theorems/1fd8a884-1203-40f5-af2f-ac84fb0dcc36
-- title:
--   Inv Fun: subst lin
-- statement:
--   The Inv Fun construction uses the subst lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L155-L159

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_lin (a : σ → MvPowerSeries σ R) (ha : HasSubst a) (A : Matrix σ σ R) (i : σ) :
    subst a (lin A (fun j => X j) i) = lin A a i := by sorry
