-- Prove2me | Theorems.hex_41.hex_d7.Thm_Formalism_MainNotions_LemmaBAlt_linear_map_exterior_sign_mul
-- name    : Formalism.MainNotions.LemmaBAlt.linear_map_exterior_sign_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:50:56.765285+00:00
-- url     : https://prove2.me/theorems/41d7778e-bb1a-56d8-a9f1-c6fe2f42f6b9
-- title:
--   Lemma BAlt: linear map exterior sign mul
-- statement:
--   The Lemma BAlt construction uses the linear map exterior sign mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L676-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L676-L681

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.linear_map_exterior_sign_mul (D : MvPolynomial (Fin N × Fin n) R →ₗ[R] MvPolynomial (Fin N × Fin n) R) (J : Finset (Fin n))
    (m : Fin n) (y : MvPolynomial (Fin N × Fin n) R) :
    D (exteriorSign _ J m * y) = exteriorSign _ J m * D y := by sorry
