-- Prove2me | Theorems.hex_2f.hex_60.Thm_Formalism_MainNotions_LemmaBAlt_B2_contrR_ne
-- name    : Formalism.MainNotions.LemmaBAlt.B2.contrR_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:13.937739+00:00
-- url     : https://prove2.me/theorems/2f6052f3-3eb2-512f-9d09-5762833551d1
-- title:
--   B2: contr R ne
-- statement:
--   The B2 construction uses the contr R ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L207-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L207-L211

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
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
open Formalism.MainNotions.LemmaBAlt.B2
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.contrR_ne {y : Fin n → P} {Kv : Finset (Fin n) → P} {J : Finset (Fin n)} (h : contrR y Kv J ≠ 0) :
    ∃ m, m ∉ J ∧ Kv (insert m J) ≠ 0 := by sorry
