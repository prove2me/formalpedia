-- Prove2me | Theorems.hex_28.hex_34.Thm_Formalism_MainNotions_Inhab_twoPrimeField_class_eq
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_class_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:22.62851+00:00
-- url     : https://prove2.me/theorems/2834ba2f-0e1f-5ad3-8558-71e7badc9538
-- title:
--   Inhab: two Prime Field class eq
-- statement:
--   The Inhab construction uses the two Prime Field class eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L251-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L251-L251

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)

theorem Formalism.MainNotions.Inhab.twoPrimeField_class_eq (p : ℕ) : (host2 B u0 ex).cls p = (host2 B u0' ex').cls p := by sorry
