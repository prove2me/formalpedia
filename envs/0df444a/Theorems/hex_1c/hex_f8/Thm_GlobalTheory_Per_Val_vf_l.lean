-- Prove2me | Theorems.hex_1c.hex_f8.Thm_GlobalTheory_Per_Val_vf_l
-- name    : GlobalTheory.Per.Val.vf_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:33:37.216154+00:00
-- url     : https://prove2.me/theorems/1cf8ed54-9151-5638-b227-8cb0c54e2280
-- title:
--   Val: vf l
-- statement:
--   The Val construction uses the vf l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L162-L167

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.Val
variable {l : ℕ} [Fact l.Prime]
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Per.Val.vf_l : _root_.GlobalTheory.Per.Val.vf ((l : ℕ) : _root_.Formalism.BasicNotions.Loc.Om l) = 1 := by sorry
