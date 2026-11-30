-- Prove2me | Theorems.hex_18.hex_80.Thm_GlobalTheory_ParHecke_Model_isCompact_parahoric
-- name    : GlobalTheory.ParHecke.Model.isCompact_parahoric
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:48:47.549306+00:00
-- url     : https://prove2.me/theorems/1880b3e6-f8e1-58fc-9c5a-8f3b2ce2c089
-- title:
--   Model: is Compact parahoric
-- statement:
--   The Model construction uses the is Compact parahoric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsCompactParahoric.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsCompactParahoric.lean#L149-L151

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem GlobalTheory.ParHecke.Model.isCompact_parahoric : IsCompact (parahoric k A D : Set (GL (A ⊕ D) k)) := by sorry
