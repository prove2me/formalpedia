-- Prove2me | Theorems.hex_39.hex_58.Thm_Formalism_MainNotions_LemmaBAlt_multideg_add
-- name    : Formalism.MainNotions.LemmaBAlt.multideg_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:10:39.28807+00:00
-- url     : https://prove2.me/theorems/39588cec-f631-58fa-a519-46798f909506
-- title:
--   Lemma BAlt: multideg add
-- statement:
--   The Lemma BAlt construction uses the multideg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L31-L32

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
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
variable {R : Type*} [CommRing R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.multideg_add (a b : Fin N × Fin k →₀ ℕ) (i : Fin N) : multideg (a + b) i = multideg a i + multideg b i := by sorry
