-- Prove2me | Theorems.hex_23.hex_a2.Thm_GlobalTheory_ThetaUnit_exists_isPullTerm
-- name    : GlobalTheory.ThetaUnit.exists_isPullTerm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:41:26.958092+00:00
-- url     : https://prove2.me/theorems/23a2c9f8-fd7d-597f-b7e8-563732a90a8f
-- title:
--   Theta Unit: exists is Pull Term
-- statement:
--   The Theta Unit construction uses the exists is Pull Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L183-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L183-L192

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}

theorem GlobalTheory.ThetaUnit.exists_isPullTerm (hw : w.IsGen) (hM : M₀.IsLB) (th : M₀.Sec) : ∃ t, IsPullTerm D φ w th t := by sorry
