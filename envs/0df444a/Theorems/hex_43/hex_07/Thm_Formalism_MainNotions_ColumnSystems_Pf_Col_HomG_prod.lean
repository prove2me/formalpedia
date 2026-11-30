-- Prove2me | Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:07.80923+00:00
-- url     : https://prove2.me/theorems/430728cb-b0c7-56ba-bf24-53fa6e9c5c42
-- title:
--   Hom G: prod
-- statement:
--   The Hom G construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L58-L65

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.prod {φ : (σ →₀ ℕ) →+ ℕ} {κ : Type} (s : Finset κ) (d : κ → ℕ) (P : κ → MvPolynomial σ R)
    (h : ∀ a ∈ s, HomG φ (d a) (P a)) : HomG φ (∑ a ∈ s, d a) (∏ a ∈ s, P a) := by sorry
