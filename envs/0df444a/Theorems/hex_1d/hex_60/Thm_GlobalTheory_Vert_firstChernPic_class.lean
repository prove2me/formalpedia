-- Prove2me | Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
-- name    : GlobalTheory.Vert.firstChernPic_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:33:15.153696+00:00
-- url     : https://prove2.me/theorems/1d601ce6-5372-50a4-b401-8ee2e23c9583
-- title:
--   Vert: first Chern Pic class
-- statement:
--   The Vert construction uses the first Chern Pic class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L521-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L521-L521

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.Vert.firstChernPic_class (L : LB X) (hL : L.IsLB) : firstChernPic (cls L hL) = c1 L hL := by sorry

attribute [defeq] GlobalTheory.Vert.firstChernPic_class
