-- Prove2me | solution 1 for ssc_cover_priority_iff
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.327281+00:00
-- url     : https://prove2.me/submissions/bbcf496a-62f0-405c-a57b-56473b81cbae

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_91.hex_8d.Thm_ssc_index_weights
import Mathlib.Combinatorics.Colex
namespace CoverPriorityProof

private def digit {m : ℕ} (i : Fin m) := m-1-i.val

private theorem injective {m : ℕ} : Function.Injective (@digit m) := by
  intro i j eq
  apply Fin.ext
  unfold digit at eq
  omega

private def score {m : ℕ} (S : Finset (Fin m)) := S.sum (fun j => 2^digit j)

private theorem scoreWeight {m : ℕ} (S : Finset (Fin m)) :
    S.sum Ssc.indexWeight+score S=S.card*2^m := by
  dsimp [score]
  rw [←Finset.sum_add_distrib]
  calc
    _ = S.sum (fun _=>2^m) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide : 0<2) (show digit i ≤ m by unfold digit; omega))
    _ = _ := by simp

private theorem below {m : ℕ} (A : Finset (Fin m)) (i : Fin m) (later : ∀ j∈A, i < j) :
    score A<2^digit i := by
  have mapped : (A.image digit).sum (fun v=>2^v)=score A := Finset.sum_image (fun _ _ _ _ eq=>injective eq)
  rw [←mapped]
  apply Nat.geomSum_lt (by decide : 2≤2)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have h := later j hj
  unfold digit
  omega

private theorem lexWeight {m : ℕ} {S T : Finset (Fin m)} {i : Fin m} (size : S.card=T.card)
    (first : Ssc.CoverOracle.earlierAt S T i) : T.sum Ssc.indexWeight < S.sum Ssc.indexWeight := by
  obtain ⟨hiT,hiS,prev⟩ := first
  let C := S∩T
  have low := below (S\C) i (by
    intro j hj
    obtain ⟨js,jc⟩ := Finset.mem_sdiff.mp hj
    by_contra! h
    rcases lt_or_eq_of_le h with h | eq
    · exact jc (Finset.mem_inter.mpr ⟨js,(prev j h).2 js⟩)
    · exact hiS (eq ▸ js))
  have item : i∈T\C := Finset.mem_sdiff.mpr ⟨hiT,fun hc=>hiS (Finset.mem_inter.mp hc).1⟩
  have high : 2^digit i ≤ score (T\C) := Finset.single_le_sum (fun j _=>Nat.zero_le (2^digit j)) item
  have ssplit : score (S\C)+score C=score S := Finset.sum_sdiff (Finset.inter_subset_left (s₁:=S) (s₂:=T))
  have tsplit : score (T\C)+score C=score T := Finset.sum_sdiff (Finset.inter_subset_right (s₁:=S) (s₂:=T))
  have one := scoreWeight S
  have two := scoreWeight T
  rw [size] at one
  omega

private theorem firstDiff {m : ℕ} {S T : Finset (Fin m)} (diff : S≠T) :
    (∃ i, Ssc.CoverOracle.earlierAt S T i) ∨ ∃ i, Ssc.CoverOracle.earlierAt T S i := by
  classical
  let D := Finset.univ.filter (fun i => ¬(i∈T ↔ i∈S))
  have nonempty : D.Nonempty := by
    by_contra no
    apply diff
    ext j
    by_contra h
    apply no
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq=>h eq.symm⟩⟩
  let i := D.min' nonempty
  have bad : ¬(i∈T ↔ i∈S) := (Finset.mem_filter.mp (Finset.min'_mem D nonempty)).2
  have prev (j) (lt : j < i) : j∈T↔j∈S := by
    by_contra h
    exact (not_le_of_gt lt) (Finset.min'_le D _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  by_cases yes : i∈T
  · exact Or.inl ⟨i,yes,fun si=>bad ⟨fun _=>si,fun _=>yes⟩,prev⟩
  · have si : i∈S := by by_contra h; exact bad ⟨fun ht=>(yes ht).elim,fun hs=>(h hs).elim⟩
    exact Or.inr ⟨i,si,yes,fun j hj=>(prev j hj).symm⟩

end CoverPriorityProof

theorem solution {m : ℕ} (S T : Finset (Fin m)) :
    T.sum Ssc.indexWeight < S.sum Ssc.indexWeight ↔
      T.card < S.card ∨ T.card=S.card ∧ ∃ i, Ssc.CoverOracle.earlierAt S T i := by
  have smaller := (ssc_index_weights m).2
  constructor
  · intro light
    rcases lt_trichotomy T.card S.card with low | same | high
    · exact Or.inl low
    · refine Or.inr ⟨same,?_⟩
      have neq : S≠T := by rintro rfl; exact (lt_irrefl _ light)
      rcases CoverPriorityProof.firstDiff neq with good | ⟨i,bad⟩
      · exact good
      · exact (not_lt_of_ge light.le (CoverPriorityProof.lexWeight same bad)).elim
    · exact (not_lt_of_ge light.le (smaller S T high)).elim
  · rintro (small | ⟨same,i,first⟩)
    · exact smaller T S small
    · exact CoverPriorityProof.lexWeight same.symm first
