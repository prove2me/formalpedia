-- Prove2me | Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_LemmaBAlt_colStep_map
-- name    : Formalism.MainNotions.LemmaBAlt.colStep_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:27:52.987158+00:00
-- url     : https://prove2.me/theorems/16ba2ef3-d5e8-4be4-9f21-107fd2e8bfaa
-- title:
--   Lemma BAlt: col Step map
-- statement:
--   The Lemma BAlt construction uses the col Step map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L177-L181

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
variable {R R' : Type*} [CommRing R] [CommRing R'] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.colStep_map (φ : R →+* R') (c : ℤ) (hP hN : ℕ) (x : Fin k → R) (Kv : Finset (Fin k) → R)
    (J : Finset (Fin k)) :
    φ (colStep c hP hN x Kv J) = colStep c hP hN (fun b => φ (x b)) (fun J => φ (Kv J)) J := by sorry
