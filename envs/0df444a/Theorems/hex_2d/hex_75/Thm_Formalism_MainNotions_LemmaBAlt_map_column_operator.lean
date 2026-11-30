-- Prove2me | Theorems.hex_2d.hex_75.Thm_Formalism_MainNotions_LemmaBAlt_map_column_operator
-- name    : Formalism.MainNotions.LemmaBAlt.map_column_operator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:54:24.986919+00:00
-- url     : https://prove2.me/theorems/2d753eda-71c4-40bc-970d-5fed082d687d
-- title:
--   Lemma BAlt: map column operator
-- statement:
--   The Lemma BAlt construction uses the map column operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L23-L26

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
variable {P Q : Type*} [CommRing P] [CommRing Q] {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.map_column_operator (φ : P →+* Q) (c : ℤ) (hP hN : ℕ) (x : Fin n → P) (K : Finset (Fin n) → P)
    (J : Finset (Fin n)) :
    φ (colStep c hP hN x K J) = colStep c hP hN (fun m => φ (x m)) (fun J => φ (K J)) J := by sorry
