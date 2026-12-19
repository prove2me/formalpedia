-- Prove2me | Theorems.hex_18.hex_58.Thm_UpperTheory_TNZ_step_prodIrr_alt
-- name    : UpperTheory.TNZ.step_prodIrr_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:44:21.253578+00:00
-- url     : https://prove2.me/theorems/18583dd8-f412-557b-9207-41614206faf1
-- title:
--   TNZ: step prod Irr alt
-- statement:
--   The TNZ construction uses the step prod Irr alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPProdIrr.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPProdIrr.lean#L62-L67

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Definitions.hex_f9.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroGDefs
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_2e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroPProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open UpperTheory UpperTheory.TNZ

theorem UpperTheory.TNZ.step_prodIrr_alt : _root_.UpperTheory.TNZ.Step_prodIrr_alt := by sorry
