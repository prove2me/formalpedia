-- Prove2me | Theorems.hex_31.hex_52.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_tieF_ycond
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.tieF_ycond
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:23.962826+00:00
-- url     : https://prove2.me/theorems/3152fe81-5215-51c9-a361-2e3012df165f
-- title:
--   Symmetric Form Blocks: tie F ycond
-- statement:
--   The Symmetric Form Blocks construction uses the tie F ycond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DegSubSingle.lean#L195-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DegSubSingle.lean#L195-L231

import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_8c.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegSubSingle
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
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
variable [NeZero r]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.tieF_ycond (LL : M.Letters N) (J : ℕ) (Mt : WithTop ℤ) (W E : Fin N) (hW : (W : ℕ) < J) (hE : (E : ℕ) < J)
    (hvW : LL.vec W = true) (hvE : LL.vec E = false)
    (x : MvPolynomial (Fin N × Fin r) ℚ_[p]) (hx : x ∈ M.YCond p (r := r) LL J Mt) :
    tieF (fun c => (W, c)) (fun c => (E, c)) x ∈ M.YCond p (r := r) LL J Mt := by sorry
