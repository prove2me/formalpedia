-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.prism_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:59.303024+00:00
-- url     : https://prove2.me/submissions/f95485c2-3418-4481-a220-e6392a4945ba

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_CatPrism_predAbove_val
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_CompanionTheory_CatPrism_sign_of_odd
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
theorem solution {A : Type*} [AddCommGroup A] (n : ℕ) (X : Fin (n + 2) → Fin (n + 1) → A)
    (Y : Fin (n + 2) → Fin (n + 1) → A) (h : ∀ i l, X i l = Y (i.succAbove l) (l.predAbove i)) :
    ∑ i : Fin (n + 2), ∑ l : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (skip i l : ℕ) • X i l +
      ∑ j : Fin (n + 2), ∑ l : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (-1 : ℤ) ^ (l : ℕ) • Y j l = 0 := by
  have hinv : Function.Involutive (fun p : Fin (n + 2) × Fin (n + 1) => (p.1.succAbove p.2, p.2.predAbove p.1)) := by
    rintro ⟨i, l⟩
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Equiv.sum_comp hinv.toPerm (fun p : Fin (n + 2) × Fin (n + 1) => (-1 : ℤ) ^ (p.1 : ℕ) • (-1 : ℤ) ^ (p.2 : ℕ) • Y p.1 p.2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i, l⟩ _
  simp only [Function.Involutive.coe_toPerm, smul_smul]
  rw [h, sign_of_odd (i : ℕ) (skip i l : ℕ) (i.succAbove l : ℕ) (l.predAbove i : ℕ), neg_smul, neg_add_cancel]
  rw [Nat.odd_iff, skip_val, succAbove_val, predAbove_val]
  split_ifs <;> omega
