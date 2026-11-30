-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegReorder.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:33.182707+00:00
-- url     : https://prove2.me/submissions/08878726-1670-4200-b058-5ea786e4257f

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Theorems.hex_be.hex_8c.Thm_GlobalTheory_CompanionTheory_BZSegReorder_arith_step
import Theorems.hex_6a.hex_1d.Thm_GlobalTheory_CompanionTheory_BZSegReorder_equiv_of_eq
import Theorems.hex_b0.hex_94.Thm_GlobalTheory_CompanionTheory_BZSegReorder_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegReorder
theorem _root_.solution (hcomm : GlobalTheory.BZSeg.LUnlinkedComm k) (hswap : GlobalTheory.BZSeg.SwapProd k) {h N : ℕ} {Δ : Fin h → Segment k}
    {x : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) (hL : ∀ i, IsLSeg (Δ i) (x i).rep) (a b : ℕ) (hb : b < h)
    (hun : ∀ (c : ℕ) (hc : c < h), a < c → c < b → ¬ (Δ ⟨c, hc⟩).Linked (Δ ⟨b, hb⟩))
    (t : ℕ) (ht : a + t < b) :
    ∃ σ : Equiv.Perm (Fin h), Reach x hd σ ∧
      σ ⟨b - t, lt_of_le_of_lt (Nat.sub_le b t) hb⟩ = ⟨b, hb⟩ ∧ ∀ i : Fin h, i.1 < b - t → σ i = i := by
  induction t with
  | zero => exact ⟨1, fun hd' => equiv_of_eq rfl hd hd', rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := arith_step ht hb
    obtain ⟨σ, hE, hp, hfix⟩ := ih q6
    have e1 : (⟨b - (t + 1) + 1, q1⟩ : Fin h) = ⟨b - t, lt_of_le_of_lt (Nat.sub_le b t) hb⟩ := Fin.ext q2
    have s0 : σ ⟨b - (t + 1), Nat.lt_of_succ_lt q1⟩ = ⟨b - (t + 1), Nat.lt_of_succ_lt q1⟩ := hfix _ q3
    have s1 : σ ⟨b - (t + 1) + 1, q1⟩ = ⟨b, hb⟩ := by rw [e1]; exact hp
    refine ⟨σ * Equiv.swap (⟨b - (t + 1), Nat.lt_of_succ_lt q1⟩ : Fin h) ⟨b - (t + 1) + 1, q1⟩, ?_, ?_, ?_⟩
    · refine step hcomm hswap hd hL σ hE _ q1 _ ?_
      rw [s0, s1]
      exact hun _ _ q4 q5
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, s1]
    · intro i hi
      have n0 : i ≠ ⟨b - (t + 1), Nat.lt_of_succ_lt q1⟩ := fun e => by rw [e] at hi; exact lt_irrefl _ hi
      have n1 : i ≠ ⟨b - (t + 1) + 1, q1⟩ := fun e => by
        rw [e] at hi
        exact absurd hi (Nat.not_lt.2 (Nat.le_succ _))
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne n0 n1]
      exact hfix i (lt_of_lt_of_le hi (Nat.sub_le_sub_left (Nat.le_succ t) b))
end GlobalTheory.CompanionTheory.BZSegReorder
