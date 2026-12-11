-- Prove2me | Theorems.hex_08.hex_d2.Thm_GlobalTheory_ColumnGerm_exists_germ_on_copies
-- name    : GlobalTheory.ColumnGerm.exists_germ_on_copies
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T15:41:10.405488+00:00
-- url     : https://prove2.me/theorems/08d28679-974f-52ae-bbc5-36713e992033
-- title:
--   Column Germ: exists germ on copies
-- statement:
--   The Column Germ construction uses the exists germ on copies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGermOnCopiesSameValue.lean#L97-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGermOnCopiesSameValue.lean#L97-L115

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Definitions.hex_e2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditiveStatement
import Definitions.hex_16.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegralStatement
import Definitions.hex_2a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIntegralUnitsSubgroupExpHomProofStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinearStatement
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnitStatement
import Definitions.hex_e0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeHermitianCombinationOfStepsStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProofStatement
import Definitions.hex_28.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionIntegralPointOfStepsStatement
import Definitions.hex_c1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitIsotropicFrameIntegralOfStepsStatement
import Definitions.hex_4a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeIdempotentApproximationsDVRProofStatement
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitEntriesMatrixInverseClosedProof
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProofStatement
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProofStatement
import Definitions.hex_b0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionLieAlgebraOfPrimeIdempotentApproxStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfStepsStatement
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitStepsStatement
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRetractionOfLimitStepsStatement
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnCopiesSameValue
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst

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
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ColumnGerm

theorem GlobalTheory.ColumnGerm.exists_germ_on_copies : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (p : ℕ) [Fact p.Prime] (la : PointsOfFlagModel.abelian₂ p c) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la.1 T.V io e → ∀ (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y) (X : ValExt T p) (cx : Lt1 Dw → ℕ) (n : ℕ) (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → T.V), IsCols c T io p cx B → ∀ (N k : ℕ) (f : MvPowerSeries (Σ _ : GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.Col cx, Fin (chD Ch.ch)) X.C), MvIsInt (vX_vp X) f → ∃ g : PS X.C n (chD Ch.ch), MvIsInt (vX_vp X) g ∧ (((N : ℝ) : ℝ) : WithTop ℝ) ≤ vX_vp X (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.nabX Ch X cx B k g - derivAt0 (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.polyH X.C cx) (MvPowerSeries.subst (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.expH Ch X cx) f)) := by sorry
