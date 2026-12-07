-- Prove2me | Theorems.hex_1e.hex_a6.Thm_GlobalTheory_SqTop_lBound_of
-- name    : GlobalTheory.SqTop.lBound_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:43.595402+00:00
-- url     : https://prove2.me/theorems/1ea6f23e-dd5b-583a-9b9a-e28f827fb089
-- title:
--   Sq Top: l Bound of
-- statement:
--   The Sq Top construction uses the l Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLValueUpperBoundPermutedWeightsOfFE.lean#L16-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLValueUpperBoundPermutedWeightsOfFE.lean#L16-L91

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeLFunctionLeZetaThreeHalvesPowStatement
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompletedHeckeLCMOneLePhragmenLindelofStatement
import Definitions.hex_b3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmValueCharacterConductorExponentsStatement
import Definitions.hex_8f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSizesLogBoundStatement
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLValueUpperBoundPermutedWeightsOfFE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.SqTop GlobalTheory.FunObj GlobalTheory.FunObj.SqNum Formalism.BasicNotions GlobalTheory.ChiGrid Formalism.IndefR.Links
open GlobalTheory GlobalTheory.SqTop

theorem GlobalTheory.SqTop.lBound_of : GlobalTheory.Published.HeckeFunctionalEquationAbs → GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds.CompletedLBoundedInStrips → FieldDat → LBound := by sorry
