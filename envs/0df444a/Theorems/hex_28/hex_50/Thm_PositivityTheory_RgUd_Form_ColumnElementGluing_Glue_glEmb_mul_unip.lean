-- Prove2me | Theorems.hex_28.hex_50.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_glEmb_mul_unip
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmb_mul_unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:28.630039+00:00
-- url     : https://prove2.me/theorems/28509091-97a5-52e1-90c9-a607d45918e0
-- title:
--   Glue: gl Emb mul unip
-- statement:
--   The Glue construction uses the gl Emb mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L245-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L245-L253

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

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmb_mul_unip (n : ℕ) (g : GL (Fin n) k) (x : Fin n → k) :
    glEmb k n g * unip k n (Multiplicative.ofAdd x) =
      unip k n (Multiplicative.ofAdd ((g : Matrix (Fin n) (Fin n) k) *ᵥ x)) * glEmb k n g := by sorry
