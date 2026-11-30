-- Prove2me | Theorems.hex_21.hex_c3.Thm_Formalism_MainNotions_PlaneGram_coe_initSet_zero
-- name    : Formalism.MainNotions.PlaneGram.coe_initSet_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:46.659259+00:00
-- url     : https://prove2.me/theorems/21c325d0-3714-5733-b0c6-2e7b29d1e2de
-- title:
--   Plane Gram: coe init Set zero
-- statement:
--   The Plane Gram construction uses the coe init Set zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpan.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpan.lean#L14-L15

import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_75.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G.Joints.PlaneGramSpan
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.coe_initSet_zero (N : ℕ) : ((initSet N 0 : Finset (Fin N)) : Set (Fin N)) = ∅ := by sorry
