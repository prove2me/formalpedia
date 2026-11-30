-- Prove2me | Theorems.hex_41.hex_49.Thm_GlobalTheory_AlphaPair_DegenDir_cv_sq_zero
-- name    : GlobalTheory.AlphaPair.DegenDir.cv_sq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:37.468774+00:00
-- url     : https://prove2.me/theorems/41494d7f-d640-5324-9f4c-78e7b3d680d7
-- title:
--   Degen Dir: cv sq zero
-- statement:
--   The Degen Dir construction uses the cv sq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L74-L88

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}

theorem GlobalTheory.AlphaPair.DegenDir.cv_sq_zero {ga : Fin d → PowerSeries R} (h : ∀ j, PowerSeries.constantCoeff (ga j) = 0) {e : A}
    (he : e ^ 2 = 0) : cv ga e = fun j => PowerSeries.coeff 1 (ga j) • e := by sorry
