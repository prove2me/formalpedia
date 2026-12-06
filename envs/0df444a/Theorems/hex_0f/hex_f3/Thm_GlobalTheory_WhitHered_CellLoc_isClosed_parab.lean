-- Prove2me | Theorems.hex_0f.hex_f3.Thm_GlobalTheory_WhitHered_CellLoc_isClosed_parab
-- name    : GlobalTheory.WhitHered.CellLoc.isClosed_parab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:09:35.273344+00:00
-- url     : https://prove2.me/theorems/0ff3a6bc-675f-5526-a49c-23dd7c20b71c
-- title:
--   Cell Loc: is Closed parab
-- statement:
--   The Cell Loc construction uses the is Closed parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellHeightLocalReduction.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellHeightLocalReduction.lean#L35-L42

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenSetOfLeRank
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellHeightLocalReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.WhitHered Matrix Topology Pointwise
open GlobalTheory GlobalTheory.WhitHered GlobalTheory.WhitHered.CellLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N c : ℕ} {m : Fin c → ℕ}

theorem GlobalTheory.WhitHered.CellLoc.isClosed_parab (e : (Σ a, Fin (m a)) ≃ Fin N) : IsClosed (parab k e : Set (GL (Fin N) k)) := by sorry
