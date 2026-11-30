-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.comp_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:52.359134+00:00
-- url     : https://prove2.me/submissions/ccc3c282-82ac-4b5b-bbe9-7b019c14dd60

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
theorem _root_.solution (r n : ℕ) (c : Cn Φ.rees n) :
    comp Φ r (d Φ.rees n c) = d (Φ.S r).fn n (comp Φ r c) := by
  funext s
  let e : Φ.rees.obj (s.obj (Fin.last (n + 1))) →+ (Φ.S r).fn.obj (s.obj (Fin.last (n + 1))) :=
    Pi.evalAddMonoidHom (fun r => (Φ.S r).S (s.obj (Fin.last (n + 1)))) r
  change e (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Φ.rees.map (toLast i s)).hom (c (face i s))) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((Φ.S r).fn.map (toLast i s)).hom (comp Φ r c (face i s))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl
end GlobalTheory.CompanionTheory.ReesUp
