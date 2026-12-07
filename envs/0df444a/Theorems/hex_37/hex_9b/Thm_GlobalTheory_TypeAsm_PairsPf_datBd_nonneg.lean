-- Prove2me | Theorems.hex_37.hex_9b.Thm_GlobalTheory_TypeAsm_PairsPf_datBd_nonneg
-- name    : GlobalTheory.TypeAsm.PairsPf.datBd_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:08.665603+00:00
-- url     : https://prove2.me/theorems/379b43cd-1beb-59b2-93e1-3beb4e2306f0
-- title:
--   Pairs Pf: dat Bd nonneg
-- statement:
--   The Pairs Pf construction uses the dat Bd nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermPairCountBoundOfSiegelMassRatios.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermPairCountBoundOfSiegelMassRatios.lean#L32-L35

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatibleStatement
import Definitions.hex_aa.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientModelExistsStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormNormsMinorsEqLabelProofStatement
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHoldsStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_09.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairsRowLatticeCountedViaEmbeddingsStatement
import Definitions.hex_d7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMeanStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometricEmbeddedDatumPairsEncardIsometrySmulStatement
import Definitions.hex_f4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ParameterSizeConstraintsStatement
import Definitions.hex_86.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantTermNormsGeOneAndBoundedStatement
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMeanEmbeddedPairsLeMassMulPairBoundStatement
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeansStatement
import Definitions.hex_6c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairCountBoundOfSiegelMassRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TypeAsm.PairsPf

theorem GlobalTheory.TypeAsm.PairsPf.datBd_nonneg (K : Type) [Field K] [NumberField K] [StarRing K] (k r : ℕ) (Del Db NT x : ℝ) (hD : 0 ≤ Del)
    (hDb : 0 ≤ Db) (hN : 0 ≤ NT) (hx : 0 ≤ x) : 0 ≤ GlobalTheory.DegAsm.datBd K k r Del Db NT x := by sorry
