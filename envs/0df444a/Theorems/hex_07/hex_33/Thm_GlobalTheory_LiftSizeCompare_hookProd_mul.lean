-- Prove2me | Theorems.hex_07.hex_33.Thm_GlobalTheory_LiftSizeCompare_hookProd_mul
-- name    : GlobalTheory.LiftSizeCompare.hookProd_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:53:55.601865+00:00
-- url     : https://prove2.me/theorems/07333ad8-4bc1-5e79-b573-3bd1d880f630
-- title:
--   Lift Size Compare: hook Prod mul
-- statement:
--   The Lift Size Compare construction uses the hook Prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HookREqHookProd.lean#L93-L105

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ThetaLift
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HookREqHookProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.LiftSizeCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SchurTensorLattices

theorem GlobalTheory.LiftSizeCompare.hookProd_mul (n : ℕ) (ν : ℕ → ℕ) (hν : ∀ x y, x ≤ y → y < n → ν y ≤ ν x) :
    hookProd n ν * ∏ r ∈ Finset.range n, ∏ l ∈ Finset.Ioo r n, (ν r - ν l + (l - r)) =
      ∏ r ∈ Finset.range n, (ν r + n - 1 - r).factorial := by sorry
