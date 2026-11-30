-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEnd.exists_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:13.474688+00:00
-- url     : https://prove2.me/submissions/9d54a6c2-4b61-462f-93e9-d2ae1ad78ce0

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Theorems.hex_eb.hex_ab.Thm_GlobalTheory_CompanionTheory_TowerEnd_step_succ
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEnd
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.TowerEnd
theorem _root_.solution (a : ℕ → IdF A) {n : ℕ} (h : ∀ k, Subsingleton (CH.H (sq (a k) (a (k + 1))) (n + 1)))
    {z : Q A (n + 1)} (hz : Vals (a 0) z) (hd : dQ A (n + 1) z = 0) :
    ∃ y : ℕ → Q A n, (∀ k, Vals (a k) (y k)) ∧
      ∀ k, Vals (a k) (z - dQ A n (∑ i ∈ Finset.range k, y i)) := by
  have hs : ∀ (k : ℕ) (w : St a n k), ∃ y : Q A n, Vals (a k) y ∧ Vals (a (k + 1)) (w.1 - dQ A n y) :=
    fun k w => step_succ _ _ (h k) w.2.1 w.2.2
  choose f hf hg using hs
  let w : ∀ k, St a n k := fun k => Nat.rec ⟨z, hz, hd⟩ (fun k wk => ⟨wk.1 - dQ A n (f k wk), hg k wk, by
    have e : dQ A (n + 1) (dQ A n (f k wk)) = 0 := CH.d_d _ _ _
    rw [map_sub, wk.2.2, e, sub_zero]⟩) k
  refine ⟨fun k => f k (w k), fun k => hf k (w k), fun k => ?_⟩
  have e : ∀ k, (w k).1 = z - dQ A n (∑ i ∈ Finset.range k, f i (w i)) := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [Finset.sum_range_succ, map_add, ← sub_sub, ← ih]
  rw [← e]
  exact (w k).2.1
end GlobalTheory.CompanionTheory.TowerEnd
