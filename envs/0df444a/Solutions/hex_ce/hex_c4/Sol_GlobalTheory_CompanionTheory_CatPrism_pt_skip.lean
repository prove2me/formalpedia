-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.pt_skip
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:13:21.495739+00:00
-- url     : https://prove2.me/submissions/80a2e773-a5f2-45df-b7d7-3d8a3e688c81

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_CatPrism_predAbove_val
import Theorems.hex_5b.hex_9d.Thm_GlobalTheory_CompanionTheory_CatPrism_skip_val
import Theorems.hex_8d.hex_b8.Thm_GlobalTheory_CompanionTheory_CatPrism_succAbove_val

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
theorem solution {m : ℕ} (i : Fin (m + 2)) (l : Fin (m + 1)) :
    i.predAbove ∘ (skip i l).succAbove = (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext x
  apply Fin.ext
  simp only [Function.comp, succAbove_val, predAbove_val, skip_val]
  split_ifs <;> omega
