-- Prove2me | Theorems.hex_2e.hex_c1.Thm_GlobalTheory_AmpTK_kfin_zero
-- name    : GlobalTheory.AmpTK.kfin_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:13:12.931216+00:00
-- url     : https://prove2.me/theorems/2ec12826-8bf0-5612-93b0-c429cb0286e2
-- title:
--   Amp TK: kfin zero
-- statement:
--   The Amp TK construction uses the kfin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneBesselTorOfHyps.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneBesselTorOfHyps.lean#L33-L37

import Definitions.hex_b9.hex_ce.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPtRepTrDat
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JEqOrbInt
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselCellGapConstantStatement
import Mathlib
import Definitions.hex_12.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselCoefficientNonzero
import Definitions.hex_df.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellTrivialStabiliserAndMeasuresStatement
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairSpaceMajorantIntegrableBigCellStatement
import Definitions.hex_73.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallCellRelevantPointsHaarQuotientMajorantStatement
import Definitions.hex_9a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivity
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselCoefficientNonzeroExists
import Definitions.hex_29.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneBesselTorOfHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpTK
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S BranchingSupport GlobalTheory.CellAmp

theorem GlobalTheory.AmpTK.kfin_zero {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) :
    Formalism.MainNotions.S.IsKFinHpk (k := k) (r := r) σ 0 := by sorry
