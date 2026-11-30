-- Prove2me | Theorems.hex_3f.hex_cc.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commutator_relation
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commutator_relation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:08.360992+00:00
-- url     : https://prove2.me/theorems/3fcc8efe-032c-55d3-8917-b39dc37ecc82
-- title:
--   Column Families: gl Operators Embedded commutator relation
-- statement:
--   The Column Families construction uses the gl Operators Embedded commutator relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L48-L63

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

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commutator_relation (he : Function.Injective e) (a b c d : Fin m) :
    glOpsE F LL S e a b * glOpsE F LL S e c d - glOpsE F LL S e c d * glOpsE F LL S e a b =
      (if b = c then glOpsE F LL S e a d else 0) - (if d = a then glOpsE F LL S e c b else 0) := by sorry
