-- Prove2me | Theorems.hex_33.hex_cd.Thm_GlobalTheory_T_abs_logRootDisc_sub_log_hostPrime_le
-- name    : GlobalTheory.T.abs_logRootDisc_sub_log_hostPrime_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:35:15.883725+00:00
-- url     : https://prove2.me/theorems/33cd02dd-41c2-5c5d-b82c-548f5198ad8b
-- title:
--   T: abs log Root Disc sub log host Prime le
-- statement:
--   The T construction uses the abs log Root Disc sub log host Prime le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ba.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogRootDiscSubLogHostPrimeLe
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_30.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogRootDiscSubLogHostPrimeLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abs_logRootDisc_sub_log_hostPrime_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), |GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E - Real.log H.d| ≤ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects.lrd E := by sorry
