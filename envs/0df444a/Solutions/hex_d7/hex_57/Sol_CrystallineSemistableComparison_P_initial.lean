-- Prove2me | solution 1 for CrystallineSemistableComparison.P.initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:05:40.4272+00:00
-- url     : https://prove2.me/submissions/c393b4ca-b0c1-4046-a254-7099b516427a

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_11.hex_d2.Thm_GlobalTheory_T_initial_object_augmented_resolution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) (T₀ : C) (h : Limits.IsInitial T₀), (cx F).ResUpTo 1 (aug F fun T => (F.map (h.to T)).hom) := GlobalTheory.T.initial_object_augmented_resolution
end CrystallineSemistableComparison.P
