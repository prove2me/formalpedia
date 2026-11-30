-- Prove2me | Theorems.hex_06.hex_6a.Thm_GlobalTheory_Chamber_ConstEps_epsOf_smul
-- name    : GlobalTheory.Chamber.ConstEps.epsOf_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:03.630177+00:00
-- url     : https://prove2.me/theorems/066ae07c-34c9-463f-93bf-718cae751e68
-- title:
--   Const Eps: eps Of smul
-- statement:
--   The Const Eps construction uses the eps Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonSumLeviZero.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonSumLeviZero.lean#L47-L55

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZeroStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependentStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber Filter Topology
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ConstEps
variable {k : ℕ}

theorem GlobalTheory.Chamber.ConstEps.epsOf_smul (s : Finset (SV k)) (b : SV k → A0 k) (l : A0 k) {t : ℝ} (ht : t ≠ 0) :
    (t : ℂ) ^ s.card * epsOf s b (t • l) = epsOf s b l := by sorry
