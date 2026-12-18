-- Prove2me | solution 1 for ExpAssortNest.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:16:50.962166+00:00
-- url     : https://prove2.me/submissions/d9208432-30ac-4a6b-98be-1c43b083156e

import Theorems.hex_ca.hex_2c.Thm_ExpAssortNest_proposition_6
open ExpAssortNest Finset
noncomputable section
variable {n : ℕ} (M : NestedLogit n)
private abbrev mass (S : Finset (Fin n)) := ∑ N ∈ M.P.parts, M.nestWeight N S
private lemma masspos {S : Finset (Fin n)} (hne : S.Nonempty) : 0 < mass M S := by
  obtain ⟨i,hi⟩ := hne
  have hn : M.nest i ∈ M.P.parts := M.P.part_mem.mpr (mem_univ i)
  have hi' : i ∈ M.nest i ∩ S := mem_inter.mpr ⟨M.P.mem_part_self.mpr (mem_univ i),hi⟩
  apply sum_pos'
  · intro N hN
    unfold NestedLogit.nestWeight
    split_ifs with hz he
    · exact (M.vNest_pos N hN hz).le
    · rfl
    · exact Real.rpow_nonneg (sum_nonneg fun j _ => (M.v_pos j).le) _
  · refine ⟨_,hn,?_⟩
    unfold NestedLogit.nestWeight
    have he : (M.nest i ∩ S).Nonempty := ⟨i,hi'⟩
    split_ifs with hz
    · exact M.vNest_pos _ hn hz
    · exact Real.rpow_pos_of_pos (sum_pos (fun j _ => M.v_pos j) he) _
private def scale (S : Finset (Fin n)) := (1 + mass M S) / mass M S
private lemma scalePos {S : Finset (Fin n)} (h : S.Nonempty) : 0 < scale M S :=
  div_pos (by have := masspos M h; positivity) (masspos M h)
private lemma rescale (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    M.phiNo i S = M.phi (some i) S * scale M S := by
  have hp := masspos M (show S.Nonempty from ⟨i,hi⟩)
  simp only [NestedLogit.phiNo,NestedLogit.phi,hi,if_true,scale]
  dsimp only [mass] at hp ⊢
  field_simp <;> ring
private lemma boostScale (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    M.bfNo S i = M.bf S (some i) * (scale M S / scale M univ) := by
  simp only [NestedLogit.bfNo,NestedLogit.bf,rescale M S i hi,rescale M univ i (mem_univ i)]
  ring
theorem solution {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (h1 : M.Identifiable) (h4 : M.GeneralPosition F) (S : Finset (Fin n)) (hS : S ∈ F) :
    (∀ i ∈ S,
      (M.nest i ⊆ S → (∀ k ∈ S, M.bfNo S i ≤ M.bfNo S k) ∧
        ∀ j ∈ S, M.nest j ⊆ S → M.bfNo S i = M.bfNo S j) ∧
      (¬ M.nest i ⊆ S → ∀ j ∈ S, j ≠ i → (M.nest i = M.nest j ↔ M.bfNo S i = M.bfNo S j)) ∧
      (∀ j ∈ S, M.bfNo S i = M.bfNo S j → (∃ k ∈ S, M.bfNo S k < M.bfNo S i) →
        M.nest i = M.nest j) ∧
      (∀ j ∈ S, M.bfNo S i ≠ M.bfNo S j → M.nest i ≠ M.nest j)) ∧
    ((∃ i ∈ S, M.nest i ⊆ S) →
      minBF M.bfNo S = (M.P.parts.filter (fun N => N ⊆ S)).biUnion id) ∧
    (S.Nonempty → (¬ ∃ i ∈ S, M.nest i ⊆ S) →
      ∃ N ∈ M.P.parts, ¬ N ⊆ S ∧ minBF M.bfNo S ⊂ N ∧ minBF M.bfNo S = N ∩ S) := by
  classical
  have ded := proposition_6 M F h1 h4 S hS
  let baseline := M.bf S none * (scale M S / scale M univ)
  have pos (i) (hi : i ∈ S) : 0 < scale M S / scale M univ :=
    div_pos (scalePos M ⟨i,hi⟩) (scalePos M ⟨i,mem_univ i⟩)
  have full (i) (hi : i ∈ S) (h : M.nest i ⊆ S) : M.bfNo S i = baseline := by
    rw [boostScale M _ _ hi,(ded i hi).1 h]
  have partialB (i) (hi : i ∈ S) (h : ¬ M.nest i ⊆ S) : baseline < M.bfNo S i := by
    rw [boostScale M _ _ hi]
    exact mul_lt_mul_of_pos_right ((ded i hi).2.1 h).1 (pos i hi)
  have lower (i) (hi : i ∈ S) : baseline ≤ M.bfNo S i := by
    by_cases h : M.nest i ⊆ S
    · exact (full i hi h).symm.le
    · exact (partialB i hi h).le
  have scaled (i j) (hi : i ∈ S) (hj : j ∈ S) : M.bfNo S i = M.bfNo S j ↔ M.bf S (some i) = M.bf S (some j) := by
    rw [boostScale M _ _ hi,boostScale M _ _ hj,mul_left_inj' (pos i hi).ne']
  have same (i j) (hi : i ∈ S) (hj : j ∈ S) (h : ¬ M.nest i ⊆ S) :
      M.nest i = M.nest j ↔ M.bfNo S i = M.bfNo S j := by
    by_cases he : j = i
    · simp [he]
    · exact ((ded i hi).2.1 h).2 j hj he |>.trans (scaled i j hi hj).symm
  refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨fun h => ⟨fun k hk => (full i hi h).le.trans (lower k hk),fun j hj h' => (full i hi h).trans (full j hj h').symm⟩,
      fun h j hj _ => same i j hi hj h,?_,fun j hj ne => (ded i hi).2.2.2.2 j hj ((scaled i j hi hj).not.mp ne)⟩
    intro j hj he ⟨k,hk,hlt⟩
    apply (same i j hi hj ?_).mpr he
    intro h
    exact (not_lt_of_ge ((full i hi h).le.trans (lower k hk))) hlt
  · rintro ⟨i,hi,hs⟩
    ext j
    simp only [minBF,mem_filter,mem_biUnion,id_eq]
    constructor
    · rintro ⟨hj,hm⟩
      have hsub : M.nest j ⊆ S := by
        by_contra h
        exact (not_lt_of_ge ((hm i hi).trans (full i hi hs).le)) (partialB j hj h)
      exact ⟨M.nest j,⟨M.P.part_mem.mpr (mem_univ j),hsub⟩,M.P.mem_part_self.mpr (mem_univ j)⟩
    · rintro ⟨N,⟨hn,hs'⟩,hj⟩
      have e : M.nest j = N := M.P.part_eq_of_mem hn hj
      exact ⟨hs' hj,fun k hk => (full j (hs' hj) (e ▸ hs')).le.trans (lower k hk)⟩
  · intro hne hall
    obtain ⟨i,hi,hm⟩ := S.exists_min_image (M.bfNo S) hne
    have hsub : ¬ M.nest i ⊆ S := fun h => hall ⟨i,hi,h⟩
    have e : minBF M.bfNo S = M.nest i ∩ S := by
      ext j
      simp only [minBF,mem_filter,mem_inter]
      have hn : j ∈ M.nest i ↔ M.nest j = M.nest i := M.P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)
      constructor
      · rintro ⟨hj,hj'⟩
        exact ⟨hn.mpr ((same i j hi hj hsub).mpr ((hm j hj).antisymm (hj' i hi))).symm,hj⟩
      · rintro ⟨hj,hs'⟩
        have hb := (same i j hi hs' hsub).mp (hn.mp hj).symm
        exact ⟨hs',fun k hk => hb ▸ hm k hk⟩
    refine ⟨_,M.P.part_mem.mpr (mem_univ i),hsub,?_,e⟩
    rw [e]
    exact ssubset_of_subset_of_ne inter_subset_left (fun h => hsub (inter_eq_left.mp h))
