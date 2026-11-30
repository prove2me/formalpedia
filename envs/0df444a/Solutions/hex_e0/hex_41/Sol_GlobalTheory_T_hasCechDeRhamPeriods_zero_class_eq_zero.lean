-- Prove2me | solution 1 for GlobalTheory.T.hasCechDeRhamPeriods_zero_class_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:19.878618+00:00
-- url     : https://prove2.me/submissions/d57cf254-d2b4-43db-9c59-0a3919d80238

import Mathlib
import Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsZeroClassEqZero
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsZeroClassEqZeroStatement
import Theorems.hex_32.hex_cb.Thm_GlobalTheory_CechPer_zero_periods_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ q, IsPer u.ex u.Λ 0 q → q = 0 := by
  first | exact @GlobalTheory.CechPer.zero_periods_eq_zero | exact GlobalTheory.CechPer.zero_periods_eq_zero | (intros; apply GlobalTheory.CechPer.zero_periods_eq_zero <;> assumption)
end _root_.GlobalTheory.T
