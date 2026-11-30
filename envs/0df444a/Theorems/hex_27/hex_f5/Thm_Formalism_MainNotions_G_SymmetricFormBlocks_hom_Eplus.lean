-- Prove2me | Theorems.hex_27.hex_f5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_hom_Eplus
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.hom_Eplus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:39.518135+00:00
-- url     : https://prove2.me/theorems/27f56557-140a-5adb-8fa9-58fc52929f9a
-- title:
--   Symmetric Form Blocks: hom Eplus
-- statement:
--   The Symmetric Form Blocks construction uses the hom Eplus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean#L59-L71

import Definitions.hex_98.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfValuationBound
import Definitions.hex_71.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.hom_Eplus (a : Fin (N + 1)) :
    IsWeightedHomogeneous (wL (r := r) G a) (G.Eplus p (r := r))
      ((if Fin.castSucc G.uPos = a then 1 else 0) + (if Fin.last N = a then 1 else 0)) := by sorry
