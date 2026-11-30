-- Prove2me | Theorems.hex_2a.hex_1f.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_colEl__a8da4aa2dfc0
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_colEl__a8da4aa2dfc0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:01.878626+00:00
-- url     : https://prove2.me/theorems/2a1f9ba2-da75-5ee7-b6ef-159c40989349
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue lvl Char col El  a8da4aa2dfc0: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue lvl Char col El  a8da4aa2dfc0
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue lvl Char col El  a8da4aa2dfc0 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue lvl Char col El  a8da4aa2dfc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L214-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L214-L229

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_colEl__a8da4aa2dfc0 (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) :
    lvlChar k ψ N (m + 1) ⟨colEl k m N h x, colEl_mem_derUnip' h x⟩ = Circle.toUnits (ψ (xi0 k m ⬝ᵥ x)) := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«lvlChar_colEl'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_colEl__a8da4aa2dfc0
