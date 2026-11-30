-- Prove2me | solution 1 for AgnosticTNS.Aux.PTH.path_schedule_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:06.562544+00:00
-- url     : https://prove2.me/submissions/11591055-af3f-4a5b-bf6a-ea497366be31

import Mathlib
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_00.hex_d4.Def_AgnosticTNS_Supplement_cwOrd
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr

namespace AgnosticTNS.Aux.PTHpf
open AgnosticTNS AgnosticTNS.Supplement

/-- The path schedule of a linear ordering `π`: `S_i = {v : π v ≤ i}`, `F_i = {π⁻¹ i}`,
`I_i = {i - 1}` (empty for the first step). -/
def pathSeq {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) : LearningSequence n where
  L := n
  L_pos := hn
  S := fun i => Finset.univ.filter fun v => π v ≤ i
  I := fun i => if h : i.val = 0 then ∅ else {⟨i.val - 1, by omega⟩}
  F := fun i => {π.symm i}
  S_nonempty := fun i => ⟨π.symm i, by simp⟩
  I_lt := by
    intro i j hj
    split_ifs at hj with h
    · simp at hj
    · rw [Finset.mem_singleton] at hj; subst hj; rw [Fin.lt_def]; simp; omega
  S_eq := by
    intro i
    ext v
    have e : v = π.symm i ↔ π v = i := ⟨fun h => by simp [h], fun h => by simp [← h]⟩
    split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.biUnion_empty,
        Finset.union_empty, Finset.mem_singleton, e, Fin.le_def, Fin.ext_iff]
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_biUnion,
        Finset.mem_union, Finset.mem_singleton, e, Fin.le_def, Fin.ext_iff]
      omega
  F_disjoint_S := by
    intro i j hj
    split_ifs at hj with h
    · simp at hj
    · rw [Finset.mem_singleton] at hj; subst hj
      simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply, Fin.le_def]
      omega
  S_disjoint := by
    intro i j hj k hk hjk
    split_ifs at hj hk with h
    · simp at hj
    · rw [Finset.mem_singleton] at hj hk; exact absurd (hj.trans hk.symm) hjk
  F_disjoint := by
    intro i j hij
    simp only [Finset.disjoint_singleton]
    intro h; exact hij (π.symm.injective h)
  parent_unique := by
    intro j hj
    refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩
    · dsimp only
      rw [dif_neg (by omega), Finset.mem_singleton]
      ext; simp
    · intro i hi
      split_ifs at hi with h
      · simp at hi
      · rw [Finset.mem_singleton, Fin.ext_iff] at hi
        ext; simp at hi ⊢; omega
  root_no_parent := by
    intro i
    split_ifs with h
    · simp
    · rw [Finset.mem_singleton, Fin.ext_iff]; simp; omega
  S_root := by
    ext v; simp [Fin.le_def]; omega

lemma mem_I {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) (i j : Fin n) :
    j ∈ (pathSeq π hn).I i ↔ j.val + 1 = i.val := by
  unfold pathSeq
  dsimp only
  split_ifs with h
  · simp; omega
  · rw [Finset.mem_singleton, Fin.ext_iff]; simp; omega

end AgnosticTNS.Aux.PTHpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.PTHpf in
theorem solution {n : ℕ} (d χ : ℕ) (hn : 0 < n) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) :
    ∃ Ls : LearningSequence n, Ls.L = n ∧
      (∀ i : Fin Ls.L, ∃ k : Fin n, k.val = i.val ∧
        Ls.S i = Finset.univ.filter (fun v => π v ≤ k) ∧ Ls.F i = {π.symm k}) ∧
      (∀ i j : Fin Ls.L, j ∈ Ls.I i ↔ j.val + 1 = i.val) ∧
      ∀ i : Fin Ls.L,
        rr G χ Ls i ≤ χ ^ cwOrd G π ∧
        Nat.clog d (rr G χ Ls i) ≤ max 1 (Nat.clog d (χ ^ cwOrd G π)) ∧
        aR d Ls (rr G χ Ls) i ≤ 1 + max 1 (Nat.clog d (χ ^ cwOrd G π)) := by
  have hr : ∀ i : Fin (pathSeq π hn).L, rr G χ (pathSeq π hn) i ≤ χ ^ cwOrd G π := by
    intro i
    unfold rr
    apply pow_le_pow_right₀ hχ
    unfold cwOrd
    exact Finset.le_sup (f := fun i : Fin n => (cut G (Finset.univ.filter fun v => π v ≤ i)).card)
      (Finset.mem_univ (i : Fin n))
  have hq : ∀ i : Fin (pathSeq π hn).L,
      Nat.clog d (rr G χ (pathSeq π hn) i) ≤ max 1 (Nat.clog d (χ ^ cwOrd G π)) :=
    fun i => (Nat.clog_mono_right _ (hr i)).trans (le_max_right _ _)
  refine ⟨pathSeq π hn, rfl, fun i => ⟨i, rfl, rfl, rfl⟩, ?_, fun i => ⟨hr i, hq i, ?_⟩⟩
  · exact fun i j => mem_I π hn i j
  · unfold aR
    have hF : ((pathSeq π hn).F i).card = 1 := Finset.card_singleton _
    rw [hF]
    by_cases h : (i : ℕ) = 0
    · have hI : (pathSeq π hn).I i = ∅ := Finset.eq_empty_of_forall_notMem
        (fun j hj => by have := (mem_I π hn i j).1 hj; omega)
      rw [hI]; simp
    · have hlt : i.val - 1 < (pathSeq π hn).L := by have := i.isLt; omega
      have hI : (pathSeq π hn).I i = {⟨i.val - 1, hlt⟩} := by
        ext j; rw [Finset.mem_singleton]; constructor
        · intro hj; have := (mem_I π hn i j).1 hj; ext; simp; omega
        · rintro rfl; exact (mem_I π hn i _).2 (by simp; omega)
      rw [hI, Finset.sum_singleton]; have := hq ⟨i.val - 1, hlt⟩; omega
