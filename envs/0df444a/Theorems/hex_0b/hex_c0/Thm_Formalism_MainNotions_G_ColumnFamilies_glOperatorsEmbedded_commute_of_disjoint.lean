-- Prove2me | Theorems.hex_0b.hex_c0.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_of_disjoint
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commute_of_disjoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:29.911286+00:00
-- url     : https://prove2.me/theorems/0bc0ec17-3ae3-5ac0-8ec6-18f2a6c5a709
-- title:
--   Column Families: gl Operators Embedded commute of disjoint
-- statement:
--   The Column Families construction uses the gl Operators Embedded commute of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L83-L89

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commute_of_disjoint (hd : (∀ l, l ∈ S → l ∉ T) ∨ (∀ a a', e a ≠ e' a')) (a b : Fin m) (c d : Fin m')
    (G : MvPolynomial (Fin N × Fin k) F) :
    glOpsE F LL S e a b (glOpsE F LL T e' c d G) = glOpsE F LL T e' c d (glOpsE F LL S e a b G) := by sorry
