-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.aL_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:27.640393+00:00
-- url     : https://prove2.me/submissions/62050c25-8829-46f5-baae-5eb4c1f2e333

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_succ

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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution {p : ℕ} (β : Fin (p + 2) → Co A 1) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • aL A (β ∘ j.succAbove) = 0 := by
  induction p with
  | zero =>
    rw [Fin.sum_univ_two]
    have e : ∀ γ : Fin 1 → Co A 1, aL A γ = one0 A := fun _ => rfl
    rw [e, e]
    simp
  | succ p ih =>
    have ih' := ih fun i => β i.succ
    rw [Fin.sum_univ_succ] at ih'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e0 : β ∘ (0 : Fin (p + 3)).succAbove = fun i => β i.succ := by
      funext i; simp
    have e1 : aL A (β ∘ (Fin.succ 0 : Fin (p + 3)).succAbove) = (CH.mulP A).cupC (by omega : 1 + p = p + 1) (β 0 - β 2)
        (aL A ((fun i => β i.succ) ∘ (0 : Fin (p + 2)).succAbove)) := by
      rw [aL_succ]
      refine congrArg₂ (fun x y => (CH.mulP A).cupC (by omega : 1 + p = p + 1) x y) ?_ (congrArg _ ?_)
      · simp only [Function.comp]
        congr 2
      · funext i
        simp only [Function.comp]
        congr 1
    have e2 : ∀ j : Fin (p + 1), aL A (β ∘ (Fin.succ (Fin.succ j)).succAbove) = (CH.mulP A).cupC (by omega : 1 + p = p + 1) (β 0 - β 1)
        (aL A ((fun i => β i.succ) ∘ (Fin.succ j).succAbove)) := by
      intro j
      rw [aL_succ]
      refine congrArg₂ (fun x y => (CH.mulP A).cupC (by omega : 1 + p = p + 1) x y) ?_ (congrArg _ ?_)
      · simp only [Function.comp]
        congr 2
      · funext i
        simp only [Function.comp]
        exact congrArg β (Fin.succ_succAbove_succ _ _)
    have e3 : aL A (fun i => β i.succ) = (CH.mulP A).cupC (by omega : 1 + p = p + 1) (β 1 - β 2)
        (aL A ((fun i => β i.succ) ∘ (0 : Fin (p + 2)).succAbove)) := by
      rw [aL_succ]
      refine congrArg₂ (fun x y => (CH.mulP A).cupC (by omega : 1 + p = p + 1) x y) rfl (congrArg _ ?_)
      funext i
      simp
    simp only [e2]
    rw [e0, e1, e3]
    generalize aL A ((fun i => β i.succ) ∘ (0 : Fin (p + 2)).succAbove) = B at ih' ⊢
    generalize hM : (CH.mulP A).cupC (by omega : 1 + p = p + 1) = M
    have h1 : ∑ i : Fin (p + 1), (-1 : ℤ) ^ ((Fin.succ i : Fin (p + 2)) : ℕ) • aL A ((fun i => β i.succ) ∘ (Fin.succ i).succAbove) = -B := by
      refine eq_neg_of_add_eq_zero_right ?_
      simpa using ih'
    have h2 : ∑ j : Fin (p + 1), (-1 : ℤ) ^ ((Fin.succ (Fin.succ j) : Fin (p + 3)) : ℕ) • M (β 0 - β 1) (aL A ((fun i => β i.succ) ∘ (Fin.succ j).succAbove)) =
        M (β 0 - β 1) B := by
      rw [← neg_neg B, ← h1, map_neg, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← neg_smul]
      congr 1
      simp [Fin.val_succ, pow_succ]
    rw [h2]
    simp only [map_sub, LinearMap.sub_apply, Fin.val_zero, Fin.val_succ, pow_zero, one_smul, zero_add, pow_one, neg_smul]
    abel
end GlobalTheory.CompanionTheory.ConeCech
