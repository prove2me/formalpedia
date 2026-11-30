-- Prove2me | Theorems.hex_43.hex_4c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_support_subset
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.cmap_support_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:30:45.172327+00:00
-- url     : https://prove2.me/theorems/434c75d2-304a-5f69-a31d-4152553c1fea
-- title:
--   Symmetric Form Blocks: cmap support subset
-- statement:
--   The Symmetric Form Blocks construction uses the cmap support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L87-L92

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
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
open MvPolynomial Finset Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] (f : KK O →+ ℚ_[p])

theorem Formalism.MainNotions.G.SymmetricFormBlocks.cmap_support_subset {σ : Type} (y : MvPolynomial σ (KK O)) : (cmap f y).support ⊆ y.support := by sorry
