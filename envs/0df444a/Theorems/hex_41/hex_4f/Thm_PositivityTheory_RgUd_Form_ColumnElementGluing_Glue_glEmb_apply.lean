-- Prove2me | Theorems.hex_41.hex_4f.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_glEmb_apply
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmb_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:36.268576+00:00
-- url     : https://prove2.me/theorems/414fb1a3-fed6-5bbc-83a5-6032bf7076a0
-- title:
--   Glue: gl Emb apply
-- statement:
--   The Glue construction uses the gl Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L48-L59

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

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmb_apply (n : ℕ) (g : GL (Fin n) k) (i j : Fin (n + 1)) :
    (glEmb k n g : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j =
      if hij : (i : ℕ) < n ∧ (j : ℕ) < n then (g : Matrix (Fin n) (Fin n) k) ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j := by sorry
