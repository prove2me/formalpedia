-- Prove2me | Theorems.hex_28.hex_3e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthSplit_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.orthSplit_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:21:22.36221+00:00
-- url     : https://prove2.me/theorems/283ec151-4ab6-5882-959b-ed47d1d81531
-- title:
--   Symmetric Form Blocks: orth Split of
-- statement:
--   The Symmetric Form Blocks construction uses the orth Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L27-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L27-L72

import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin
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
open MvPolynomial

theorem Formalism.MainNotions.G.SymmetricFormBlocks.orthSplit_of (hM : OrthMin) (hR : SplitRank) : OrthSplit := by sorry
