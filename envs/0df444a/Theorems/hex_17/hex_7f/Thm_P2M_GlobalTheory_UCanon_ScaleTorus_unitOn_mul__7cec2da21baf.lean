-- Prove2me | Theorems.hex_17.hex_7f.Thm_P2M_GlobalTheory_UCanon_ScaleTorus_unitOn_mul__7cec2da21baf
-- name    : P2M_GlobalTheory_UCanon_ScaleTorus_unitOn_mul__7cec2da21baf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:27:45.238171+00:00
-- url     : https://prove2.me/theorems/177fd889-c98e-5cc5-857e-9edf3aca00f0
-- title:
--   P2 M Global Theory UCanon Scale Torus unit On mul  7cec2da21baf: P2 M Global Theory UCanon Scale Torus unit On mul  7cec2da21baf
-- statement:
--   The P2 M Global Theory UCanon Scale Torus unit On mul  7cec2da21baf construction uses the P2 M Global Theory UCanon Scale Torus unit On mul  7cec2da21baf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTauScaledGeneratorTorusMonomial.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitTauScaledGeneratorTorusMonomial.lean#L13-L15

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_5a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTauScaledGeneratorTorusMonomial
import Theorems.hex_8c.hex_25.Thm_P2M_GlobalTheory_ChTor_unitOn_mul__13d379126316

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.ScaleTorus

theorem P2M_GlobalTheory_UCanon_ScaleTorus_unitOn_mul__7cec2da21baf {R : Type} [CommRing R] (x y : Rˣ) : unitOn (x * y) = unitOn x * unitOn y := by sorry

alias «GlobalTheory».«UCanon».«ScaleTorus».«unitOn_mul'» := P2M_GlobalTheory_UCanon_ScaleTorus_unitOn_mul__7cec2da21baf
