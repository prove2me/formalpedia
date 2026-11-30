-- Prove2me | Theorems.hex_11.hex_76.Thm_Formalism_MainNotions_Pf14_sum_comp_image
-- name    : Formalism.MainNotions.Pf14.sum_comp_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:36.692553+00:00
-- url     : https://prove2.me/theorems/1176f9b4-3df5-5ab3-98f0-d99917b4dfd1
-- title:
--   Pf14: sum comp image
-- statement:
--   The Pf14 construction uses the sum comp image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L11-L20

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Pf14.sum_comp_image {R σ M : Type*} [CommSemiring R] [AddCommMonoid M] (wt : σ → M) (φ : MvPolynomial σ R) :
    ∑ D ∈ φ.support.image (Finsupp.weight wt), weightedHomogeneousComponent wt D φ = φ := by sorry
