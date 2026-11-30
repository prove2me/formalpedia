-- Prove2me | Theorems.hex_22.hex_31.Thm_PositivityTheory_HtPt_Farsharp_hodgeTateCokerSharp
-- name    : PositivityTheory.HtPt.Farsharp.hodgeTateCokerSharp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:31:46.332226+00:00
-- url     : https://prove2.me/theorems/2231a0fc-9a55-58a0-871c-f1f29f4b83fd
-- title:
--   Farsharp: hodge Tate Coker Sharp
-- statement:
--   The Farsharp construction uses the hodge Tate Coker Sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Farsharp.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Farsharp.lean#L103-L113

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
import Definitions.hex_e1.hex_56.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpB
import Definitions.hex_53.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Farsharp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O)
  (hp : v (p : C) < 1)

theorem PositivityTheory.HtPt.Farsharp.hodgeTateCokerSharp : GlobalTheory.CompanionTheory.Ar.HT.HodgeTateCokerSharp := by sorry
