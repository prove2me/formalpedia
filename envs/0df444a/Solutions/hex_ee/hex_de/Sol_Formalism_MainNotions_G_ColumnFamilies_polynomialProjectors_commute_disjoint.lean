-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.polynomialProjectors_commute_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:37:02.678182+00:00
-- url     : https://prove2.me/submissions/b7bd574d-5f8e-4098-9356-89d5db9b8a00

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_0b.hex_c0.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_of_disjoint
import Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_decomposition
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm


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
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : ProjectorsCommuteDisjoint := by
  intro F _ _ N m m' k LL S S' e e' _ _ hdis pr pr' sys sys' a b
  refine glOperatorsEmbedded_commute_decomposition LL S S' e e' pr pr' sys sys' (fun c d mu x hx => ?_) a b
  exact isoSub_map_of_comm _ (glOpsE F LL S' e' c d)
    (fun a b y => glOperatorsEmbedded_commute_of_disjoint LL S' S e' e (Or.inr fun a' a h => hdis a a' h.symm) c d a b y) mu x hx
end Formalism.MainNotions.G.ColumnFamilies
