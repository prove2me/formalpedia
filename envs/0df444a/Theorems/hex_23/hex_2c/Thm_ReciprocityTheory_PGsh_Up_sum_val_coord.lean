-- Prove2me | Theorems.hex_23.hex_2c.Thm_ReciprocityTheory_PGsh_Up_sum_val_coord
-- name    : ReciprocityTheory.PGsh.Up.sum_val_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:08:27.549871+00:00
-- url     : https://prove2.me/theorems/232c18e9-f26c-50c8-9bbb-f8a38a1fe4bf
-- title:
--   Up: sum val coord
-- statement:
--   The Up construction uses the sum val coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumValCoord.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumValCoord.lean#L25-L33

import Definitions.hex_ce.hex_73.Def_ReciprocityTheory_DualLattices_MonomialDeterminantStatement
import Definitions.hex_42.hex_1c.Def_ReciprocityTheory_DualLattices_ProdEraseUpdate
import Definitions.hex_51.hex_8b.Def_ReciprocityTheory_DualLattices_SumValCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up

theorem ReciprocityTheory.PGsh.Up.sum_val_coord (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    ∑ α : ι → ZMod p, (α j).val = p ^ (Fintype.card ι - 1) * (p * (p - 1) / 2) := by sorry
