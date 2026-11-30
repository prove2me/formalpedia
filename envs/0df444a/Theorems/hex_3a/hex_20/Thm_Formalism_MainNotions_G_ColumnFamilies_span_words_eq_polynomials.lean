-- Prove2me | Theorems.hex_3a.hex_20.Thm_Formalism_MainNotions_G_ColumnFamilies_span_words_eq_polynomials
-- name    : Formalism.MainNotions.G.ColumnFamilies.span_words_eq_polynomials
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:03:02.0021+00:00
-- url     : https://prove2.me/theorems/3a20750d-ac6e-5cd8-96ba-9ee1057b43bd
-- title:
--   Column Families: span words eq polynomials
-- statement:
--   The Column Families construction uses the span words eq polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L78-L86

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.G.ColumnFamilies.span_words_eq_polynomials (R : Type) [CommRing R] : Submodule.span R (Set.range (wd LL B R)) = Pol R n B := by sorry
