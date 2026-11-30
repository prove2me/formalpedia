-- Prove2me | Theorems.hex_2c.hex_74.Thm_GlobalTheory_FinWeil_Model_wd_at_zero
-- name    : GlobalTheory.FinWeil.Model.wd_at_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:05:55.783675+00:00
-- url     : https://prove2.me/theorems/2c746aed-91d5-5412-a1aa-925631794875
-- title:
--   Model: wd at zero
-- statement:
--   The Model construction uses the wd at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdelicWeilRepresentationModel.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdelicWeilRepresentationModel.lean#L28-L30

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_d3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsExtensionOfDense
import Definitions.hex_90.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdelicHermitianCharacterPairingPropertiesStatement
import Definitions.hex_34.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticeSelfDualStatement
import Definitions.hex_8c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticePropertiesStatement
import Definitions.hex_65.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteAdeleExtendedCharacterOfCurveStatement
import Definitions.hex_a1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleAtOfIrreducibleTameStatement
import Definitions.hex_a7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctionsStatement
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdelicWeilRepresentationModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.Model

theorem GlobalTheory.FinWeil.Model.wd_at_zero (D : D7) (T : Tor D) {a d : ℕ} (G : VC D a d → ℂ) : Wd D T 0 G = G := by sorry
