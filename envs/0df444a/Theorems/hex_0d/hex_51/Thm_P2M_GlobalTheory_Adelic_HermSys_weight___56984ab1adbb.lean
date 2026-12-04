-- Prove2me | Theorems.hex_0d.hex_51.Thm_P2M_GlobalTheory_Adelic_HermSys_weight___56984ab1adbb
-- name    : P2M_GlobalTheory_Adelic_HermSys_weight___56984ab1adbb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:14:08.008478+00:00
-- url     : https://prove2.me/theorems/0d512b85-32ec-5319-97fa-e5841e996eac
-- title:
--   P2 M Global Theory Adelic Herm Sys weight   56984ab1adbb: P2 M Global Theory Adelic Herm Sys weight   56984ab1adbb
-- statement:
--   The P2 M Global Theory Adelic Herm Sys weight   56984ab1adbb construction uses the P2 M Global Theory Adelic Herm Sys weight   56984ab1adbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasBoundedPolesGlobalData.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasBoundedPolesGlobalData.lean#L47-L50

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
open GlobalTheory GlobalTheory.Adelic
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.Adelic.HermSys
variable (T : HermSys F)

theorem P2M_GlobalTheory_Adelic_HermSys_weight___56984ab1adbb (hb : T.BasePointFree) (hh : T.Hermitian) (σ : F →+* ℂ) (i : T.L.ι) (y : CxPts T.str σ) :
    (T.weight hb hh σ).φ i y = Real.log (archSize (T.A σ) (fun j => secVal T.str σ (T.b j) i y) ^ 2) := by sorry

alias «GlobalTheory».«Adelic».«HermSys».«weight_φ» := P2M_GlobalTheory_Adelic_HermSys_weight___56984ab1adbb
