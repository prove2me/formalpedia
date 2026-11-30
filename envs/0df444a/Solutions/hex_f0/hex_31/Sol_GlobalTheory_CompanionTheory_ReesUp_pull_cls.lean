-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.pull_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:10.082285+00:00
-- url     : https://prove2.me/submissions/3fad9096-bfc1-4338-9a9d-cd4d77aa11d2

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) (j : ℕ) (a : Cn F j) (ha : (cx F).d j a = 0)
    (hb : (cx (G ⋙ F)).d j ((Mor.restrict F G).pullC j a) = 0) :
    (Mor.restrict F G).pull j ((cx F).cls a ha) = (cx (G ⋙ F)).cls ((Mor.restrict F G).pullC j a) hb := rfl
end GlobalTheory.CompanionTheory.ReesUp
