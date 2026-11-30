-- Prove2me | Theorems.hex_23.hex_5c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_coeff_cmap
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.coeff_cmap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:52:18.364967+00:00
-- url     : https://prove2.me/theorems/235c24a5-2e01-51f5-aa58-387b75090192
-- title:
--   Symmetric Form Blocks: coeff cmap
-- statement:
--   The Symmetric Form Blocks construction uses the coeff cmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L78-L87

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.coeff_cmap {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L) (y : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (cmap f y) = f (y.coeff m) := by sorry
