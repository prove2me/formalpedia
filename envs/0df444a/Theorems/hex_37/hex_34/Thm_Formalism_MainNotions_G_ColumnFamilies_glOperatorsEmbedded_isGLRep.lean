-- Prove2me | Theorems.hex_37.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_isGLRep
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_isGLRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:28.42724+00:00
-- url     : https://prove2.me/theorems/3734d6b6-c439-5097-a071-6c4b86a010d7
-- title:
--   Column Families: gl Operators Embedded is GLRep
-- statement:
--   The Column Families construction uses the gl Operators Embedded is GLRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L180-L181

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

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_isGLRep (he : Function.Injective e) : IsGLRep (glOpsE F LL S e) := by sorry
