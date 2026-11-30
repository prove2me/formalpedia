-- Prove2me | Theorems.hex_18.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_column_operator_diag
-- name    : Formalism.MainNotions.LemmaBAlt.column_operator_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:06.953326+00:00
-- url     : https://prove2.me/theorems/1847840e-563e-5dd8-9084-f48f4883e786
-- title:
--   Lemma BAlt: column operator diag
-- statement:
--   The Lemma BAlt construction uses the column operator diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L857-L869
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L857-L869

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
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.column_operator_diag {P : Type*} [CommRing P] (a : Fin n) (c : ℤ) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    columnOperator P a a c K J = (if 1 ≤ c then (if a ∈ J then (1 : ℤ) else 0) else (if a ∈ J then -1 else 0)) • K J := by sorry
