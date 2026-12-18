-- Prove2me | solution 1 for ExpAssortNest.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:07:35.993655+00:00
-- url     : https://prove2.me/submissions/2ea036f5-a162-4b21-abb1-af30d65053ea

import Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
open ExpAssortNest Finset
noncomputable section
variable {n : ℕ} (M : NestedLogit n)
private abbrev den (S : Finset (Fin n)) := 1 + ∑ N ∈ M.P.parts, M.nestWeight N S
private lemma denpos (S : Finset (Fin n)) : 0 < den M S := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro N hN
  unfold NestedLogit.nestWeight
  split_ifs with h he
  · exact (M.vNest_pos _ hN h).le
  · rfl
  · exact Real.rpow_nonneg (sum_nonneg fun j _ => (M.v_pos j).le) _
private lemma outsidepos (S : Finset (Fin n)) : 0 < M.bf S none :=
  div_pos (one_div_pos.mpr (denpos M S)) (one_div_pos.mpr (denpos M univ))
private lemma factor (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    M.bf S (some i) = M.mult (M.nest i) S * M.bf S none := by
  let N := M.nest i
  have hN : N ∈ M.P.parts := M.P.part_mem.mpr (mem_univ i)
  have hin : i ∈ N := M.P.mem_part_self.mpr (mem_univ i)
  have hp : (N ∩ S).Nonempty := ⟨i,mem_inter.mpr ⟨hin,hi⟩⟩
  have hA : 0 < ∑ j ∈ N, M.v j := sum_pos (fun j _ => M.v_pos j) ⟨i,hin⟩
  have hB : 0 < ∑ j ∈ N ∩ S, M.v j := sum_pos (fun j _ => M.v_pos j) hp
  have hD := denpos M S
  have hU := denpos M univ
  have hv := M.v_pos i
  change (_ / _) = _ * ((1 / den M S) / (1 / den M univ))
  simp only [NestedLogit.phi, hi, if_true, mem_univ, inter_univ]
  change (M.nestWeight N S / den M S * (M.v i / _) ) /
    (M.nestWeight N univ / den M univ * (M.v i / _)) = M.mult N S * _
  unfold NestedLogit.nestWeight NestedLogit.mult
  simp only [inter_univ]
  by_cases hz : M.lam N = 0
  · have hw := M.vNest_pos N hN hz
    simp only [hz, if_true,hp,show N.Nonempty from ⟨i,hin⟩,sub_zero,Real.rpow_one]
    field_simp
    change ((∑ j ∈ N, M.v j) * (∑ j ∈ N ∩ S, M.v j)) / (∑ j ∈ N ∩ S, M.v j) = _
    field_simp
  · simp only [hz,if_false,Real.div_rpow hA.le hB.le, Real.rpow_sub hA,Real.rpow_sub hB,Real.rpow_one]
    have ha := Real.rpow_pos_of_pos hA (M.lam N)
    have hb := Real.rpow_pos_of_pos hB (M.lam N)
    field_simp
    change ((∑ j ∈ N, M.v j) * (∑ j ∈ N ∩ S, M.v j)) / (∑ j ∈ N ∩ S, M.v j) = _
    field_simp
private lemma mult_full (S N : Finset (Fin n)) (h : N ⊆ S) (hne : N.Nonempty) :
    M.mult N S = 1 := by
  have hp : 0 < ∑ j ∈ N, M.v j := sum_pos (fun j _ => M.v_pos j) hne
  simp [NestedLogit.mult, inter_eq_left.mpr h, hp.ne']
private lemma mult_partial (h1 : M.Identifiable) (S N : Finset (Fin n))
    (hn : N ∈ M.P.parts) (hp : (N ∩ S).Nonempty) (hs : ¬ N ⊆ S) : 1 < M.mult N S := by
  obtain ⟨i,hi⟩ := hp
  have hpos : 0 < ∑ j ∈ N ∩ S, M.v j := sum_pos (fun j _ => M.v_pos j) ⟨i,hi⟩
  obtain ⟨k,hk,hks⟩ := not_subset.mp hs
  have hlt : ∑ j ∈ N ∩ S, M.v j < ∑ j ∈ N, M.v j := by
    apply sum_lt_sum_of_subset inter_subset_left hk (by simp [hks]) (M.v_pos k)
    exact fun j _ _ => (M.v_pos j).le
  apply Real.one_lt_rpow ((one_lt_div hpos).mpr hlt)
  apply sub_pos.mpr
  apply lt_of_le_of_ne (M.lam_le_one _ hn)
  intro he
  obtain ⟨a,ha⟩ := card_eq_one.mp ((h1 _ hn).mp he)
  have := mem_inter.mp hi
  subst N
  simp_all
theorem solution {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (h1 : M.Identifiable) (h4 : M.GeneralPosition F) (S : Finset (Fin n)) (hS : S ∈ F) :
    ∀ i ∈ S,
      (M.nest i ⊆ S → M.bf S (some i) = M.bf S none) ∧
      (¬ M.nest i ⊆ S → M.bf S none < M.bf S (some i) ∧
        ∀ j ∈ S, j ≠ i → (M.nest i = M.nest j ↔ M.bf S (some i) = M.bf S (some j))) ∧
      (M.bf S (some i) = M.bf S none → ∀ k, k ∉ S → M.nest i ≠ M.nest k) ∧
      (∀ j ∈ S, M.bf S (some i) = M.bf S (some j) → M.bf S none < M.bf S (some i) →
        M.nest i = M.nest j) ∧
      (∀ j ∈ S, M.bf S (some i) ≠ M.bf S (some j) → M.nest i ≠ M.nest j) := by
  intro i hi
  have data (j) (hj : j ∈ S) := factor M S j hj
  have inside (j) (hj : j ∈ S) : (M.nest j ∩ S).Nonempty :=
    ⟨j, mem_inter.mpr ⟨M.P.mem_part_self.mpr (mem_univ j), hj⟩⟩
  have part (j) : M.nest j ∈ M.P.parts := M.P.part_mem.mpr (mem_univ j)
  have full (j) (hj : j ∈ S) (hs : M.nest j ⊆ S) : M.bf S (some j) = M.bf S none := by
    rw [data j hj, mult_full M _ _ hs (M.P.nonempty_of_mem_parts (part j)), one_mul]
  have boost (j) (hj : j ∈ S) (hs : ¬ M.nest j ⊆ S) : M.bf S none < M.bf S (some j) := by
    rw [data j hj]
    exact lt_mul_of_one_lt_left (outsidepos M S) (mult_partial M h1 _ _ (part j) (inside j hj) hs)
  have same (j) (hj : j ∈ S) (he : M.nest i = M.nest j) : M.bf S (some i) = M.bf S (some j) := by rw [data i hi,data j hj,he]
  have inferNest (j) (hj : j ∈ S) (he : M.bf S (some i) = M.bf S (some j))
      (hb : M.bf S none < M.bf S (some i)) : M.nest i = M.nest j := by
    by_contra ne
    have pi : M.nest i ∩ S ≠ M.nest i := fun e => hb.ne' (full i hi (inter_eq_left.mp e))
    have pj : M.nest j ∩ S ≠ M.nest j := fun e => hb.ne' (he.trans (full j hj (inter_eq_left.mp e)))
    have diff := h4 S hS _ (part i) _ (part j) ne (inside i hi) pi (inside j hj) pj
    rw [data i hi, data j hj] at he
    exact diff (mul_right_cancel₀ (outsidepos M S).ne' he)
  refine ⟨full i hi, fun hs => ⟨boost i hi hs, fun j hj _ => ⟨same j hj, fun e => inferNest j hj e (boost i hi hs)⟩⟩, ?_, inferNest, fun j hj ne e => ne (same j hj e)⟩
  intro he k hk e
  have sub : M.nest i ⊆ S := by by_contra hn; exact (boost i hi hn).ne he.symm
  rw [e] at sub
  exact hk (sub (M.P.mem_part_self.mpr (mem_univ k)))
