-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.faceMap_castSucc_comp_eq_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:05:56.018094+00:00
-- url     : https://prove2.me/submissions/9bce7e26-8b2b-422b-8d28-f72e2ab4b350

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution {n : ℕ} (i : Fin (n+1)) :
    bb i.castSucc ∘ i.succ.castSucc.succAbove = bb i.succ ∘ i.succ.castSucc.succAbove := by (funext x; first | (apply Fin.ext; simp only [Function.comp_apply, vsA, vpA, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, id]; split_ifs <;> omega) | (simp only [Function.comp_apply, vbb, vsA, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last]; split_ifs <;> first | rfl | (exfalso; omega)))
end CrystallineSemistableComparison.Auxfc
