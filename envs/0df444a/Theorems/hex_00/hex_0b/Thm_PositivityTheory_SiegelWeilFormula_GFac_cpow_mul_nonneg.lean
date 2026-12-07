-- Prove2me | Theorems.hex_00.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_GFac_cpow_mul_nonneg
-- name    : PositivityTheory.SiegelWeilFormula.GFac.cpow_mul_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:25.314704+00:00
-- url     : https://prove2.me/theorems/000bce0e-a6fd-5329-995a-c0c4c3459387
-- title:
--   GFac: cpow mul nonneg
-- statement:
--   The GFac construction uses the cpow mul nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/SelfDualMeasureLatticeOne.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/SelfDualMeasureLatticeOne.lean#L18-L41

import Definitions.hex_36.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TupSplit
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
import Definitions.hex_65.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_EvalVSingleVSame
import Definitions.hex_cd.hex_26.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TrPairGramFE
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
import Definitions.hex_3d.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SelfDualMeasureLatticeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GFac.cpow_mul_nonneg (x r : ℝ) (hr : 0 ≤ r) (w : ℂ) :
    (((x * r : ℝ)) : ℂ) ^ w = (x : ℂ) ^ w * (r : ℂ) ^ w := by sorry
