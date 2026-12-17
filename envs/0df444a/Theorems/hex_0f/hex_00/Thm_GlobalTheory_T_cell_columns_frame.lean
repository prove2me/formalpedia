-- Prove2me | Theorems.hex_0f.hex_00.Thm_GlobalTheory_T_cell_columns_frame
-- name    : GlobalTheory.T.cell_columns_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:14.476251+00:00
-- url     : https://prove2.me/theorems/0f00fee2-ca68-5377-be9a-9b9b96887410
-- title:
--   T: cell columns frame
-- statement:
--   The T construction uses the cell columns frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellColumnsFrameStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellColumnsFrameStatement.lean#L13-L14

import Mathlib
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrame
import Mathlib
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cell_columns_frame : ∀ (ι : Type) [Fintype ι] (N : ℕ) (w : ι → Equiv.Perm (Fin N)) (τ : ι), VB.IsFrame (cellCol ι N w τ) := by sorry
