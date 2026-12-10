-- Prove2me | Theorems.hex_00.hex_f8.Thm_GlobalTheory_MBLow_JetGeo_ex_sum
-- name    : GlobalTheory.MBLow.JetGeo.ex_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:23:08.926389+00:00
-- url     : https://prove2.me/theorems/00f8a5fa-0cfa-545b-be65-378082dd4e2d
-- title:
--   Jet Geo: ex sum
-- statement:
--   The Jet Geo construction uses the ex sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueConstPointsTangentEqDualFibreValue.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValueConstPointsTangentEqDualFibreValue.lean#L57-L62

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueConstPointsTangentEqDualFibreValue
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_11.hex_10.Thm_GlobalTheory_SharpObj_ex_sum
import Theorems.hex_78.hex_aa.Thm_GlobalTheory_ThetaClassical_ex_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.JetGeo
open ReciprocityTheory.ChartRestriction.G.Out.CubePf.CubeCoordinateSums

theorem GlobalTheory.MBLow.JetGeo.ex_sum {B : NumB ℂ} {g : ℕ} (d : AB B g) {J : Type} (s : Finset J) (v : J → Fin g → ℂ) :
    d.ex (∑ i ∈ s, v i) = ∏ i ∈ s, d.ex (v i) := by sorry
