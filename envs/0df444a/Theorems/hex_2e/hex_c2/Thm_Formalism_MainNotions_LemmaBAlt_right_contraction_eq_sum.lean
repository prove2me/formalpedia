-- Prove2me | Theorems.hex_2e.hex_c2.Thm_Formalism_MainNotions_LemmaBAlt_right_contraction_eq_sum
-- name    : Formalism.MainNotions.LemmaBAlt.right_contraction_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:44:18.497651+00:00
-- url     : https://prove2.me/theorems/2ec2f1a8-5410-4353-97dc-9fa14bca1ee0
-- title:
--   Lemma BAlt: right contraction eq sum
-- statement:
--   The Lemma BAlt construction uses the right contraction eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L593-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L593-L603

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
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.right_contraction_eq_sum (x : Fin n → P) (K : Finset (Fin n) → P) : contrR x K = ∑ m, x m • exteriorContraction P m K := by sorry
