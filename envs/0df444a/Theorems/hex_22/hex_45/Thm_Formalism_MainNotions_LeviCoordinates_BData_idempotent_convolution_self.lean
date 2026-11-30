-- Prove2me | Theorems.hex_22.hex_45.Thm_Formalism_MainNotions_LeviCoordinates_BData_idempotent_convolution_self
-- name    : Formalism.MainNotions.LeviCoordinates.BData.idempotent_convolution_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:36.756052+00:00
-- url     : https://prove2.me/theorems/22459d40-f7f8-506d-9d7f-3b77e61a25c6
-- title:
--   BData: idempotent convolution self
-- statement:
--   The BData construction uses the idempotent convolution self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L122-L134

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.idempotent_convolution_self (hf : X.EFix) (y : Mat X.k X.r) :
    ∫ g, X.e (Matrix.of g) * X.E2 (Matrix.of g) y ∂X.μG = X.e y := by sorry
