-- Prove2me | Theorems.hex_19.hex_37.Thm_Formalism_MainNotions_LemmaBAlt_sum_V_mul_U_eq_one
-- name    : Formalism.MainNotions.LemmaBAlt.sum_V_mul_U_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:54.608127+00:00
-- url     : https://prove2.me/theorems/1937feda-cda7-5125-8d1a-15282cd7d28c
-- title:
--   Lemma BAlt: sum V mul U eq one
-- statement:
--   The Lemma BAlt construction uses the sum V mul U eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L557-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L557-L558

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.sum_V_mul_U_eq_one : ∑ m, twistRowVector N jj m * twistColumnVector N jj m = 1 := by sorry
