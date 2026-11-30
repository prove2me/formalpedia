-- Prove2me | Theorems.hex_0c.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_eq_empty_iff_split
-- name    : Formalism.MainNotions.LemmaBAlt.B2.eq_empty_iff_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:17.333659+00:00
-- url     : https://prove2.me/theorems/0ce40eba-4cd5-5c44-8043-cd2938a01ff4
-- title:
--   B2: eq empty iff split
-- statement:
--   The B2 construction uses the eq empty iff split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L344-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L344-L345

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.eq_empty_iff_split (J : Finset (Fin (r + K))) : J = ∅ ↔ Jp J = ∅ ∧ Jt J = ∅ := by sorry
