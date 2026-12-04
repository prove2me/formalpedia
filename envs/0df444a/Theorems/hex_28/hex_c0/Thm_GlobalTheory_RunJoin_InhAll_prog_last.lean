-- Prove2me | Theorems.hex_28.hex_c0.Thm_GlobalTheory_RunJoin_InhAll_prog_last
-- name    : GlobalTheory.RunJoin.InhAll.prog_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:41:38.732933+00:00
-- url     : https://prove2.me/theorems/28c0de88-ca5d-5949-90f2-3d11e8c51dd6
-- title:
--   Inh All: prog last
-- statement:
--   The Inh All construction uses the prog last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L36-L38

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants

theorem GlobalTheory.RunJoin.InhAll.prog_last (p l g : ℕ) (i : Fin p) (h : ¬ i.1 + 1 < p) : prog p l g i = l := by sorry
