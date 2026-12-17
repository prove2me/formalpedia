-- Prove2me | Theorems.hex_36.hex_c8.Thm_GlobalTheory_UnitsEval_mul_inv_mul_cancel_comm
-- name    : GlobalTheory.UnitsEval.mul_inv_mul_cancel_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:16.601884+00:00
-- url     : https://prove2.me/theorems/36c86cf4-dc14-5f99-8889-0a95ef5b3d87
-- title:
--   Units Eval: mul inv mul cancel comm
-- statement:
--   The Units Eval construction uses the mul inv mul cancel comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPartPsiTauTangentVectorVariation.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPartPsiTauTangentVectorVariation.lean#L168-L171

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_99.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorSymbolZeroEqConnectionStatement
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleSectionUnitAtClosedPointTorusChartStatement
import Definitions.hex_a1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftedSectionDivMonomialOverChartStatement
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorShiftDivMonomialStatement
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorActsOnFourierTerms
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_4d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPartPsiTauTangentVectorVariation
import Theorems.hex_eb.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_mul_inv_mul_cancel_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitsEval

theorem GlobalTheory.UnitsEval.mul_inv_mul_cancel_comm {G : Type} [CommGroup G] (a b c d x : G) (e : ℕ) :
    (a ^ ((e : ℤ) - 1) * b * c⁻¹ * d ^ (1 - (e : ℤ))) * (d ^ ((e : ℤ) - 1) * x * x⁻¹ * d) =
      a ^ ((e : ℤ) - 1) * b * c⁻¹ * d := by sorry
