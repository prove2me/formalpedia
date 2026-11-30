-- Prove2me | Theorems.hex_1e.hex_fe.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_prod_shift
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_prod_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:18.057138+00:00
-- url     : https://prove2.me/theorems/1efe16e9-6b21-532a-8a44-0fa5b076c4d9
-- title:
--   symbol Generator Data: ph prod shift
-- statement:
--   The symbol Generator Data construction uses the ph prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L137-L146

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_prod_shift {M : Type*} [CommMonoid M] (J : ℕ) (hJ : 1 ≤ J) (g : ℤ → M) (hg : ∀ j, g (j + J) = g j) :
    ∏ j ∈ Finset.range J, g ((j : ℤ) - 1) = ∏ j ∈ Finset.range J, g (j : ℤ) := by sorry
