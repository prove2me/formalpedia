-- Prove2me | Theorems.hex_03.hex_cc.Thm_GlobalTheory_T_sizeInequalitiesNoLevelPrime_columnNormParameters
-- name    : GlobalTheory.T.sizeInequalitiesNoLevelPrime_columnNormParameters
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:27:13.672899+00:00
-- url     : https://prove2.me/theorems/03cc1989-3f83-561f-b9ec-a98524ad8da7
-- title:
--   T: size Inequalities No Level Prime column Norm Parameters
-- statement:
--   The T construction uses the size Inequalities No Level Prime column Norm Parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SizeInequalitiesNoLevelPrimeColumnNormParametersStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SizeInequalitiesNoLevelPrimeColumnNormParametersStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParameters
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParametersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizeInequalitiesNoLevelPrime_columnNormParameters : ∀ (D : D7) (L : SizeData₂ D) (CY : ℝ), HtRowsS L CY → ∀ (u : D.what₂.Word), SizeRowsS CY (numDatumOfParameters D L) (codeRec L u) := by sorry
