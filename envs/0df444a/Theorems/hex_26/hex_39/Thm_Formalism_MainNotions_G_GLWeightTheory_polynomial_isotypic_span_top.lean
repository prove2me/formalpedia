-- Prove2me | Theorems.hex_26.hex_39.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_isotypic_span_top
-- name    : Formalism.MainNotions.G.GLWeightTheory.polynomial_isotypic_span_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:12.879615+00:00
-- url     : https://prove2.me/theorems/26391bcb-ef29-563b-8388-2342d43a8db6
-- title:
--   GLWeight Theory: polynomial isotypic span top
-- statement:
--   The GLWeight Theory construction uses the polynomial isotypic span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L181-L187

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)

theorem Formalism.MainNotions.G.GLWeightTheory.polynomial_isotypic_span_top (hCR : StableSubspaceCompleteReducibility) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors) (hFin : PolynomialLocallyFinite) :
    (⨆ mu, isoSub (glOps R n LL S) mu) = ⊤ := by sorry
