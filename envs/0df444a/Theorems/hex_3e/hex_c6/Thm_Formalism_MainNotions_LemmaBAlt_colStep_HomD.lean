-- Prove2me | Theorems.hex_3e.hex_c6.Thm_Formalism_MainNotions_LemmaBAlt_colStep_HomD
-- name    : Formalism.MainNotions.LemmaBAlt.colStep_HomD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:14:51.942562+00:00
-- url     : https://prove2.me/theorems/3ec6e759-a948-5cf0-ba50-093e2d810783
-- title:
--   Lemma BAlt: col Step Hom D
-- statement:
--   The Lemma BAlt construction uses the col Step Hom D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L65-L77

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

theorem Formalism.MainNotions.LemmaBAlt.colStep_HomD (c : ℤ) (hP hN : ℕ) (hne : hP ≠ hN) (i : Fin N) (d : Fin N → ℕ)
    (x : Fin k → MvPolynomial (Fin N × Fin k) R) (Kv : Finset (Fin k) → MvPolynomial (Fin N × Fin k) R)
    (hx : ∀ b, HomD (eI i) (x b)) (hK : ∀ J, HomD d (Kv J)) (J : Finset (Fin k)) :
    HomD (eI i + d) (colStep c hP hN x Kv J) := by sorry
