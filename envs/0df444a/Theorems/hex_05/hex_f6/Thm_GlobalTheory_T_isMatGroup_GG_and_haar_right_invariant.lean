-- Prove2me | Theorems.hex_05.hex_f6.Thm_GlobalTheory_T_isMatGroup_GG_and_haar_right_invariant
-- name    : GlobalTheory.T.isMatGroup_GG_and_haar_right_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:49:04.429052+00:00
-- url     : https://prove2.me/theorems/05f6ba04-652e-4be8-a952-a147bcbb4105
-- title:
--   T: is Mat Group GG and haar right invariant
-- statement:
--   The T construction uses the is Mat Group GG and haar right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UnitaryGroupMatGroupUnimodularStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UnitaryGroupMatGroupUnimodularStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isMatGroup_GG_and_haar_right_invariant : ∀ (k r : ℕ), PI.IsMatGroup (GG k r) ∧ ∀ μG : Measure (Formalism.QuantumDeterminants.Mt k r), PI.BesselPeriodGGP.IsHaarOn (GG k r) μG → PI.IsHaarOnM (GG k r) μG ∧ PI.IsRightInvM (GG k r) μG := by sorry
