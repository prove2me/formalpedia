-- Prove2me | Theorems.hex_41.hex_9b.Thm_ReciprocityTheory_PGsh_Up_sumLat_inv_mulVec
-- name    : ReciprocityTheory.PGsh.Up.sumLat_inv_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:08:35.355799+00:00
-- url     : https://prove2.me/theorems/419b434d-0a02-50cf-b673-9fa743c96739
-- title:
--   Up: sum Lat inv mul Vec
-- statement:
--   The Up construction uses the sum Lat inv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumLatInvMulVec.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/SumLatInvMulVec.lean#L16-L37

import Definitions.hex_da.hex_6f.Def_ReciprocityTheory_DualLattices_ExistsUnitMinor
import Definitions.hex_36.hex_ed.Def_ReciprocityTheory_DualLattices_SumLatInvMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {v : Valuation C NNReal}

theorem ReciprocityTheory.PGsh.Up.sumLat_inv_mulVec {n s : ℕ} (Mτ : Fin n → Lat v (Fin s)) (w : Fin n × Fin s → C)
    (τ : Fin n) (i : Fin s) :
    ((sumLat Mτ).B⁻¹ *ᵥ w) (τ, i) = ((Mτ τ).B⁻¹ *ᵥ fun j => w (τ, j)) i := by sorry
