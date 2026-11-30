-- Prove2me | Theorems.hex_40.hex_05.Thm_GlobalTheory_ZarhinFam_bar_add
-- name    : GlobalTheory.ZarhinFam.bar_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:32.716234+00:00
-- url     : https://prove2.me/theorems/40053aa6-6450-404e-b99c-dc0849539e96
-- title:
--   Zarhin Fam: bar add
-- statement:
--   The Zarhin Fam construction uses the bar add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L83-L85

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.bar_add (d : ℕ) (a b : ord d) : bar d (a + b) = bar d a + bar d b := by sorry
