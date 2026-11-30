-- Prove2me | Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_dLvl_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.dLvl_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:19.607753+00:00
-- url     : https://prove2.me/theorems/2c613520-9f29-598d-b1a8-2123bfe9e013
-- title:
--   Symmetric Form Blocks: d Lvl eq
-- statement:
--   The Symmetric Form Blocks construction uses the d Lvl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinPosEqCast.lean#L101-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinPosEqCast.lean#L101-L154

import Definitions.hex_df.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ProdProdIte
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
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
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.dLvl_eq (hB : G.BlockOK) (j : Fin G.T.t → ℕ) (jp : ℕ) (hl : G.LevelOK j jp) (a : Fin (N + 1)) :
    dLvl G j jp a = dTot G a := by sorry
