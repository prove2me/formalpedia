-- Prove2me | Theorems.hex_0e.hex_a0.Thm_PositivityTheory_HtPt_Farsharp_lev_apply
-- name    : PositivityTheory.HtPt.Farsharp.lev_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:03.704007+00:00
-- url     : https://prove2.me/theorems/0ea04912-ce08-57cf-b76c-14af3e9ce640
-- title:
--   Farsharp: lev apply
-- statement:
--   The Farsharp construction uses the lev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpB.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpB.lean#L95-L95

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_e1.hex_56.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpB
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
variable {p : ℕ} {O : Type} [CommRing O]

theorem PositivityTheory.HtPt.Farsharp.lev_apply (G : PDivGroup p O) (n : ℕ) (w : G.omega) : lev G n w = w.1 n := by sorry
