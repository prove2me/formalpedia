-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.pt_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:15:26.049391+00:00
-- url     : https://prove2.me/submissions/3d09fe8b-4b88-4cbe-bdbb-c5e3d3143428

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_CatPrism_predAbove_val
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
theorem solution {m : ℕ} (i : Fin m) : i.succ.predAbove ∘ i.succ.castSucc.succAbove = i.castSucc.predAbove ∘ i.castSucc.succ.succAbove := by
  funext x
  apply Fin.ext
  simp only [Function.comp, predAbove_val, succAbove_val, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega
