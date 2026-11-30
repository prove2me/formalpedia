-- Prove2me | Theorems.hex_28.hex_ca.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl__b54de6144c96
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl__b54de6144c96
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:15:44.628166+00:00
-- url     : https://prove2.me/theorems/28ca89c6-670a-51a8-b1c5-99d865a821ca
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous col El  b54de6144c96: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous col El  b54de6144c96
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous col El  b54de6144c96 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue continuous col El  b54de6144c96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L165-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L165-L175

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl__b54de6144c96 {m N : ℕ} (h : m + 2 ≤ N) : Continuous (colEl k m N h) := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«continuous_colEl'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_colEl__b54de6144c96
