-- Prove2me | solution 1 for GlobalTheory.MatchCoord.hom_ext_of_separatesSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:24.859862+00:00
-- url     : https://prove2.me/submissions/22532187-f298-46d5-a043-2798e6b07d08

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_85.hex_d0.Thm_GlobalTheory_MatchCoord_isSeparated_left
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_MatchCoord_meetsOpens_of_separatesSections
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_isIntegral_left_of_isAbelianScheme_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable (P P' : PolAV (Spec (CommRingCat.of F)))
namespace GlobalTheory.MatchCoord
theorem _root_.solution {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
    (h : SeparatesSections (F := F) P.L fun j => (x j).left) {f g : P.A ⟶ P'.A} (e : ∀ j, x j ≫ f = x j ≫ g) :
    f = g :=
  have := isIntegral_left_of_isAbelianScheme_field P.A P.isAb
  have := isSeparated_left P'
  Over.OverMorphism.ext ((meetsOpens_of_separatesSections P h).hom_ext fun j => congrArg CommaMorphism.left (e j))
end GlobalTheory.MatchCoord
