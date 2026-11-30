-- Prove2me | Theorems.hex_22.hex_30.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_card_xiMons_eq
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.card_xiMons_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:47:39.522307+00:00
-- url     : https://prove2.me/theorems/2230888a-e925-5301-961f-d3a1a8a54093
-- title:
--   Symmetric Form Blocks: card xi Mons eq
-- statement:
--   The Symmetric Form Blocks construction uses the card xi Mons eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiSmulRight.lean#L129-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiSmulRight.lean#L129-L147

import Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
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
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.card_xiMons_eq (n : ℕ) : (xiMons (r := r) G n).card = dXi r n := by sorry
