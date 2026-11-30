-- Prove2me | Theorems.hex_07.hex_13.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl_apply
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.continuous_colEl_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:28.583143+00:00
-- url     : https://prove2.me/theorems/07131adc-1a60-5c9f-a25d-b8f3ee1b8385
-- title:
--   Glue: continuous col El apply
-- statement:
--   The Glue construction uses the continuous col El apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L151-L163

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.continuous_colEl_apply {m N : ℕ} (h : m + 2 ≤ N) (i j : Fin N) :
    Continuous fun x : Fin (m + 1) → k => (colEl k m N h x : Matrix (Fin N) (Fin N) k) i j := by sorry
