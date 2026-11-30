-- Prove2me | Theorems.hex_29.hex_6f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_val_fact_sum_le
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.val_fact_sum_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:11.665794+00:00
-- url     : https://prove2.me/theorems/296fcb08-ec07-4cb4-9179-07b0e9ecd5d8
-- title:
--   Symmetric Form Blocks: val fact sum le
-- statement:
--   The Symmetric Form Blocks construction uses the val fact sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ValFactSumLe.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ValFactSumLe.lean#L14-L36

import Definitions.hex_3c.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfNumericBound
import Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.val_fact_sum_le {ι : Type} (s : Finset ι) (f : ι → ℕ) (L : ℕ) (hL : Nat.log p (∑ i ∈ s, f i) ≤ L) :
    padicValNat p (∑ i ∈ s, f i)! ≤ padicValNat p (∏ i ∈ s, (f i)!) + s.card * L := by sorry
