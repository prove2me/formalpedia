-- Prove2me | Theorems.hex_48.hex_be.Thm_GlobalTheory_FlagQuotHaar_muF_trF
-- name    : GlobalTheory.FlagQuotHaar.muF_trF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:47:00.942876+00:00
-- url     : https://prove2.me/theorems/48be4096-e5cc-594c-a2a5-0f98551637fb
-- title:
--   Flag Quot Haar: mu F tr F
-- statement:
--   The Flag Quot Haar construction uses the mu F tr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagQuotientIntegralEqUniversalConstMul.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagQuotientIntegralEqUniversalConstMul.lean#L31-L34

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitary
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_b6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarIntegralEqUnitriangularChartStatement
import Definitions.hex_7d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameRealUnitaryStatement
import Definitions.hex_78.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameChartMeasureStatement
import Definitions.hex_23.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBorelInvariantTestFunctionFrameChartStatement
import Definitions.hex_8d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainSaturatedFundamentalSetFramesStatement
import Definitions.hex_38.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagQuotientIntegralEqUniversalConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.FlagQuotHaar
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.FlagQuotHaar.muF_trF {E' : Type} [Field E'] [NumberField E'] [IsCMField E'] (X : Data E r) (X' : Data E' r)
    (e : X.Ψ ≃ X'.Ψ) (hp : X.p0 = X'.p0) (φ : Frame X'.Ψ r → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, φ (trF X X' e (cpt X (baseFr X) z)) ∂muF X (baseFr X) =
      ∫⁻ z, φ (cpt X' (baseFr X') z) ∂muF X' (baseFr X') := by sorry
