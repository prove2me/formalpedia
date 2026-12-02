-- Prove2me | solution 1 for DynSetCover.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:09:28.244588+00:00
-- url     : https://prove2.me/submissions/d30ab645-42b1-4356-9b30-0499a56ff167

import Mathlib
import Definitions.hex_ac.hex_1f.Def_DynSetCover_Rounding
import Definitions.hex_68.hex_e0.Def_DynSetCover_Algorithm

section
namespace DynSetCover.Dev.L42

open DynSetCover

theorem c_pos (inst : Instance) (s : Fin inst.m) : 0 < inst.c s := by
  unfold Instance.c; positivity

theorem g_le (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) (T : Finset (Fin inst.m)) :
    inst.g j A ≤ (2 : ℝ) ^ (-j) * (∑ s ∈ T, inst.c s) +
      ((inst.above A j \ T.biUnion inst.S).card : ℝ) := by
  unfold Instance.g
  exact Finset.inf'_le _ (Finset.mem_univ T)

theorem g_ge (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) (x : ℝ)
    (h : ∀ T : Finset (Fin inst.m), x ≤ (2 : ℝ) ^ (-j) * (∑ s ∈ T, inst.c s) +
      ((inst.above A j \ T.biUnion inst.S).card : ℝ)) : x ≤ inst.g j A := by
  unfold Instance.g
  exact (Finset.le_inf'_iff _ _).2 (fun T _ => h T)

theorem g_nonneg (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) : 0 ≤ inst.g j A := by
  apply g_ge
  intro T
  have : 0 ≤ ∑ s ∈ T, inst.c s := Finset.sum_nonneg (fun s _ => (c_pos inst s).le)
  positivity

theorem g_le_card (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) :
    inst.g j A ≤ ((inst.above A j).card : ℝ) := by
  simpa using g_le inst j A ∅

theorem g_le_opt (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) :
    inst.g j A ≤ (2 : ℝ) ^ (-j) * inst.OPT A := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_mem_eq_inf' (inst.coversOf_nonempty A)
    (fun T => ∑ s ∈ T, inst.c s)
  have hOPT : inst.OPT A = ∑ s ∈ T, inst.c s := hmin
  have hcov : inst.Covers T A := (Finset.mem_filter.1 hT).2
  have h := g_le inst j A T
  have hempty : inst.above A j \ T.biUnion inst.S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro e he
    have heA : e ∈ A := (Finset.mem_filter.1 he).1
    obtain ⟨s, hs, hes⟩ := hcov e heA
    exact Finset.mem_biUnion.2 ⟨s, hs, hes⟩
  rw [hempty, ← hOPT] at h
  simpa using h

theorem above_mono (inst : Instance) (j : ℤ) {A B : Finset (Fin inst.u)} (h : A ⊆ B) :
    inst.above A j ⊆ inst.above B j := by
  intro e he
  simp only [Instance.above, Finset.mem_filter] at *
  exact ⟨h he.1, he.2⟩

theorem g_insert (inst : Instance) (j : ℤ) (A : Finset (Fin inst.u)) (e : Fin inst.u) :
    |inst.g j (insert e A) - inst.g j A| ≤ 1 := by
  have hsub : inst.above (insert e A) j ⊆ insert e (inst.above A j) := by
    intro x hx
    simp only [Instance.above, Finset.mem_filter, Finset.mem_insert] at *
    rcases hx with ⟨hx1 | hx1, hx2⟩
    · left; exact hx1
    · right; exact ⟨hx1, hx2⟩
  rw [abs_le]
  constructor
  · -- g A ≤ g (insert e A) + ... : g(insert) ≥ g A
    have : inst.g j A ≤ inst.g j (insert e A) := by
      apply g_ge
      intro T
      refine le_trans (g_le inst j A T) ?_
      have : (inst.above A j \ T.biUnion inst.S) ⊆ (inst.above (insert e A) j \ T.biUnion inst.S) :=
        Finset.sdiff_subset_sdiff (above_mono inst j (Finset.subset_insert _ _)) le_rfl
      have := Finset.card_le_card this
      have : ((inst.above A j \ T.biUnion inst.S).card : ℝ) ≤
          ((inst.above (insert e A) j \ T.biUnion inst.S).card : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · obtain ⟨T, -, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Finset (Fin inst.m)))
      (fun T => (2 : ℝ) ^ (-j) * (∑ s ∈ T, inst.c s) +
        ((inst.above A j \ T.biUnion inst.S).card : ℝ))
    have hgA : inst.g j A = _ := hmin
    have h := g_le inst j (insert e A) T
    have hc : (inst.above (insert e A) j \ T.biUnion inst.S) ⊆
        insert e (inst.above A j \ T.biUnion inst.S) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert] at *
      by_cases hxe : x = e
      · left; exact hxe
      · right; exact ⟨by simpa [hxe] using Finset.mem_of_subset hsub hx.1, hx.2⟩
    have h1 := (Finset.card_le_card hc).trans (Finset.card_insert_le _ _)
    have h2 : ((inst.above (insert e A) j \ T.biUnion inst.S).card : ℝ) ≤
        ((inst.above A j \ T.biUnion inst.S).card : ℝ) + 1 := by exact_mod_cast h1
    linarith

theorem exec_active (inst : Instance) (s : State inst) (o : Op inst) :
    (exec inst s o).active = s.active := by
  cases o <;> simp [exec]

end DynSetCover.Dev.L42

namespace DynSetCover

open Dev.L42 in
theorem chk_lemma_4_2 (inst : Instance) (A : Finset (Fin inst.u)) (j : ℤ) :
    0 ≤ inst.g j A ∧ inst.g j A ≤ ((inst.above A j).card : ℝ) ∧
    inst.g j A ≤ (2 : ℝ) ^ (-j) * inst.OPT A ∧
    (inst.above A j = ∅ → inst.g j A = 0) ∧
    (∀ e ∉ A, |inst.g j (insert e A) - inst.g j A| ≤ 1) ∧
    (∀ (s : State inst) (o : Op inst), inst.g j (exec inst s o).active = inst.g j s.active) := by
  refine ⟨g_nonneg inst j A, g_le_card inst j A, g_le_opt inst j A, ?_, fun e _ => g_insert inst j A e, ?_⟩
  · intro h
    have := g_le_card inst j A
    have := g_nonneg inst j A
    rw [h] at *
    simp at *
    linarith
  · intro s o
    rw [exec_active]

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_lemma_4_2 := @DynSetCover.chk_lemma_4_2
