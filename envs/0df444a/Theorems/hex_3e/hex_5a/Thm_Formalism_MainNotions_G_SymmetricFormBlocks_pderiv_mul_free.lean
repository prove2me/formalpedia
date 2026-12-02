-- Prove2me | Theorems.hex_3e.hex_5a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_pderiv_mul_free
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_mul_free
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:09.777673+00:00
-- url     : https://prove2.me/theorems/3e5a8f0c-98f8-5453-b3ae-230301cc98fd
-- title:
--   Symmetric Form Blocks: pderiv mul free
-- statement:
--   The Symmetric Form Blocks construction uses the pderiv mul free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L14-L16

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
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
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_mul_free (v : σ) (g f : MvPolynomial σ ℚ_[p]) (hg : pderiv v g = 0) :
    pderiv v (g * f) = g * pderiv v f := by sorry
