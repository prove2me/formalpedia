-- Prove2me | Theorems.hex_0b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_add
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:15.212509+00:00
-- url     : https://prove2.me/theorems/0b2cbc2a-a7c5-565b-9f43-53a341946b33
-- title:
--   Hom G: add
-- statement:
--   The Hom G construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L21-L27

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_add
import Theorems.hex_f1.hex_2a.Thm_Formalism_MainNotions_LemmaBAlt_HomD_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {σ R : Type} [CommRing R]

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.add {φ : (σ →₀ ℕ) →+ ℕ} {d : ℕ} {P Q : MvPolynomial σ R} (hP : HomG φ d P) (hQ : HomG φ d Q) :
    HomG φ d (P + Q) := by sorry
