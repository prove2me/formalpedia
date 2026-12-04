-- Prove2me | Theorems.hex_0c.hex_db.Thm_GlobalTheory_RowsFinMult_vol_lt_top
-- name    : GlobalTheory.RowsFinMult.vol_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:23:13.330191+00:00
-- url     : https://prove2.me/theorems/0cdb3c83-326c-5815-abb7-41fbadb99fe9
-- title:
--   Rows Fin Mult: vol lt top
-- statement:
--   The Rows Fin Mult construction uses the vol lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalRowsSpaceDiscreteSeriesCount.lean#L70-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalRowsSpaceDiscreteSeriesCount.lean#L70-L95

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_bc.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocDecOfDecGap
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativeProperties
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdempotentIntertwinerImagesCuspidalOfLevelStatement
import Definitions.hex_6d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamilyStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepresentativeBoundedEvaluation
import Definitions.hex_31.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfLe
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRowRepresentativesLowestKTypeStatement
import Definitions.hex_37.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneCountingHypotheses
import Definitions.hex_d5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInter
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_d6.hex_7c.Thm_GlobalTheory_Dec_PsiEig_LocAn_rd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RowsFinMult

theorem GlobalTheory.RowsFinMult.vol_lt_top (hV : GlobalTheory.FlagMeas.AbsoluteVolume) (B : RowsAut) (p q : ℕ) (hs : SigIs B p q)
    (hq : q ^ 2 ≤ B.I.n) (hn : 8 ≤ B.I.n) (hrd : 1 ≤ B.I.rd) :
    0 < B.I.muA B.μf B.fund ∧ B.I.muA B.μf B.fund < ⊤ := by sorry
