-- Prove2me | Theorems.hex_32.hex_e8.Thm_Formalism_MainNotions_LemmaBAlt_map_column_kernel
-- name    : Formalism.MainNotions.LemmaBAlt.map_column_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:34.110918+00:00
-- url     : https://prove2.me/theorems/32e8b26c-c146-5028-acab-d64ae9c9f3d0
-- title:
--   Lemma BAlt: map column kernel
-- statement:
--   The Lemma BAlt construction uses the map column kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L30-L43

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

theorem Formalism.MainNotions.LemmaBAlt.map_column_kernel {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {N n : ℕ}
    (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) (J : Finset (Fin n)) :
    MvPolynomial.map φ (Kcol R mu c j J) = Kcol R' mu c j J := by sorry
