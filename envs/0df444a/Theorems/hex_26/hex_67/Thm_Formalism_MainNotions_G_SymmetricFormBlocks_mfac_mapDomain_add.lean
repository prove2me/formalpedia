-- Prove2me | Theorems.hex_26.hex_67.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_mfac_mapDomain_add
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.mfac_mapDomain_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:52:50.765983+00:00
-- url     : https://prove2.me/theorems/26678576-66b6-529a-937d-7514485ba186
-- title:
--   Symmetric Form Blocks: mfac map Domain add
-- statement:
--   The Symmetric Form Blocks construction uses the mfac map Domain add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MfacMapDomainAdd.lean#L24-L32

import Definitions.hex_38.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBRenameMul
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_a2.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MfacMapDomainAdd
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
variable {k σ τ : Type} [Field k] [DecidableEq σ] [DecidableEq τ]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.mfac_mapDomain_add (e : τ → σ) (he : Function.Injective e) (a : τ →₀ ℕ) (β : σ →₀ ℕ)
    (hβ : ∀ x, β (e x) = 0) : (mfac (Finsupp.mapDomain e a + β) : k) = mfac a * mfac β := by sorry
