-- Prove2me | solution 1 for GreedNorm.lemma_3_4_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:47.262376+00:00
-- url     : https://prove2.me/submissions/6b0ce525-451c-4f33-a404-8440c449a8bc

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_c4.hex_62.Def_SubmodOrder_Subadditive
import Definitions.hex_c8.hex_1d.Def_SubsamplingSM_Offline_IsMonotoneSetFn
import Definitions.hex_64.hex_ef.Def_GreedNorm_partialLoadVec

open GreedNorm

private theorem subadditive_biUnion_le {U ι : Type} [DecidableEq U]
    (f : Finset U → ℝ) (hf : SubmodOrder.Subadditive f) (X : ι → Finset U)
    (s : Finset ι) (hne : s.Nonempty) : f (s.biUnion X) ≤ ∑ c ∈ s, f (X c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hf _ _).trans (add_le_add le_rfl (ih hs))
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hempty]

private theorem symnorm_sum_le {ι : Type} {m : ℕ}
    (g : (Fin m → ℝ) → ℝ) (hg : SymNormLoad.IsMonotoneSymmetricNorm g)
    (x : ι → Fin m → ℝ) (s : Finset ι) : g (∑ c ∈ s, x c) ≤ ∑ c ∈ s, g (x c) := by
  classical
  have hz : g (0 : Fin m → ℝ) = 0 := by
    simpa using hg.smul 0 (0 : Fin m → ℝ)
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.triangle _ _).trans (add_le_add le_rfl ih)

theorem solution {U : Type} [Fintype U] [DecidableEq U] {m : ℕ}
    (load : Fin m → Finset U → ℝ) (hnn : ∀ i S, 0 ≤ load i S)
    (hmono : ∀ i, SubsamplingSM.Offline.IsMonotoneSetFn (load i))
    (hsub : ∀ i, SubmodOrder.Subadditive (load i))
    (g : (Fin m → ℝ) → ℝ) (hg : SymNormLoad.IsMonotoneSymmetricNorm g)
    {ι : Type} [Fintype ι] [Nonempty ι] (C : ι → U → Option (Fin m)) (σ : U → Fin m)
    (hσ : ∀ e, ∃ c, C c e = some (σ e)) :
    (∀ i, partialLoadVec load (fun e => some (σ e)) i ≤ ∑ c, partialLoadVec load (C c) i) ∧
      g (partialLoadVec load (fun e => some (σ e))) ≤ ∑ c, g (partialLoadVec load (C c)) ∧
      ∀ B : ℝ, (∀ c, g (partialLoadVec load (C c)) ≤ B) →
        g (partialLoadVec load (fun e => some (σ e))) ≤ (Fintype.card ι : ℝ) * B := by
  classical
  have hpoint : ∀ i, partialLoadVec load (fun e => some (σ e)) i ≤
      ∑ c, partialLoadVec load (C c) i := by
    intro i
    let X : ι → Finset U := fun c => Finset.univ.filter (fun e => C c e = some i)
    have hcover : Finset.univ.filter (fun e => some (σ e) = some i) ⊆
        Finset.univ.biUnion X := by
      intro e he
      have hei : σ e = i := Option.some.inj ((Finset.mem_filter.mp he).2)
      obtain ⟨c, hc⟩ := hσ e
      apply Finset.mem_biUnion.mpr
      exact ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hei ▸ hc⟩⟩
    exact (hmono i _ _ hcover).trans
      (subadditive_biUnion_le (load i) (hsub i) X Finset.univ Finset.univ_nonempty)
  have hcost : g (partialLoadVec load (fun e => some (σ e))) ≤
      ∑ c, g (partialLoadVec load (C c)) := by
    apply le_trans (hg.mono _ (∑ c, partialLoadVec load (C c)) ?_ ?_)
      (symnorm_sum_le g hg (fun c => partialLoadVec load (C c)) Finset.univ)
    · intro i
      exact hnn i _
    · intro i
      simpa using hpoint i
  refine ⟨hpoint,hcost,?_⟩
  intro B hB
  calc
    _ ≤ ∑ c, g (partialLoadVec load (C c)) := hcost
    _ ≤ ∑ _c : ι, B := Finset.sum_le_sum (fun c _ => hB c)
    _ = _ := by simp
