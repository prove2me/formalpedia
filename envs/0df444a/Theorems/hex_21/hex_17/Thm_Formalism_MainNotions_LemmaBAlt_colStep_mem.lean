-- Prove2me | Theorems.hex_21.hex_17.Thm_Formalism_MainNotions_LemmaBAlt_colStep_mem
-- name    : Formalism.MainNotions.LemmaBAlt.colStep_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:23.291787+00:00
-- url     : https://prove2.me/theorems/211731c2-a399-59c8-bf74-e292dd1ccb9b
-- title:
--   Lemma BAlt: col Step mem
-- statement:
--   The Lemma BAlt construction uses the col Step mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L84-L91

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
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
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.colStep_mem (Sg : Subalgebra A R) (c : ℤ) (hP hN : ℕ) (x : Fin k → R) (Kv : Finset (Fin k) → R)
    (hx : ∀ b, x b ∈ Sg) (hK : ∀ J, Kv J ∈ Sg) (J : Finset (Fin k)) : colStep c hP hN x Kv J ∈ Sg := by sorry
