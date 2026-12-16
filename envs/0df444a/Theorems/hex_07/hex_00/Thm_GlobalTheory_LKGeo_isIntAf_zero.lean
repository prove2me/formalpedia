-- Prove2me | Theorems.hex_07.hex_00.Thm_GlobalTheory_LKGeo_isIntAf_zero
-- name    : GlobalTheory.LKGeo.isIntAf_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:54.503201+00:00
-- url     : https://prove2.me/theorems/0700000a-e8b3-5f34-b203-a37548c50220
-- title:
--   LKGeo: is Int Af zero
-- statement:
--   The LKGeo construction uses the is Int Af zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitConstant.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatHermUnitConstant.lean#L14-L14

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_b8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKGeo
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKGeo.isIntAf_zero : IsIntAf (0 : AfP p) := by sorry
