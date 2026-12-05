-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.up_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:36:55.859228+00:00
-- url     : https://prove2.me/submissions/69f53162-1afc-494b-a59d-0c7cfbc826de

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem solution (s : ComposableArrows C' n) :
    up s 0 (Fin.last n) = (homOfLE (Fin.zero_le _), 𝟙 (s.obj (Fin.last n))) := by
  exact Prod.ext (Subsingleton.elim _ _) ((congrArg s.map (Subsingleton.elim _ _)).trans (s.map_id _))
