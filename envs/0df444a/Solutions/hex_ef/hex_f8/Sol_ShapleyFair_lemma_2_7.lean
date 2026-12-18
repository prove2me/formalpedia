-- Prove2me | solution 1 for ShapleyFair.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:24.088618+00:00
-- url     : https://prove2.me/submissions/35e186fa-6188-45aa-840c-c8b686f1b199

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair Finset

private lemma first_average {n : ℕ} (hn : 0 < n) (i : Fin n) (a : ℝ) :
    (∑ π : Equiv.Perm (Fin n), if predecessors π i = ∅ then a else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = a / n := by
  let z : Fin n := ⟨0, hn⟩
  let F (j : Fin n) (π : Equiv.Perm (Fin n)) := if π j = z then a else 0
  have hfirst (π : Equiv.Perm (Fin n)) : predecessors π i = ∅ ↔ π i = z := by
    constructor
    · intro h
      by_contra hne
      have hlt : z < π i := lt_of_le_of_ne (Nat.zero_le (π i).val : z ≤ π i) (Ne.symm hne)
      have hm : π.symm z ∈ predecessors π i := by simp [predecessors, hlt]
      simp [h] at hm
    · intro h
      exact eq_empty_iff_forall_notMem.mpr fun j hj => by
        have ht := (mem_filter.mp hj).2
        rw [h] at ht
        exact Nat.not_lt_zero _ ht
  have same (j : Fin n) : (∑ π, F i π) = ∑ π, F j π := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro π
    simp [F, Equiv.Perm.mul_apply]
  have count : (n : ℝ) * (∑ π, F i π) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * a := by
    calc
      _ = ∑ _j : Fin n, ∑ π, F i π := by simp
      _ = ∑ j : Fin n, ∑ π, F j π := sum_congr rfl fun j _ => same j
      _ = ∑ π : Equiv.Perm (Fin n), ∑ j, F j π := sum_comm
      _ = _ := by simp [F, ← Equiv.eq_symm_apply]
  simp_rw [hfirst]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  simpa only [F, mul_comm] using count

private lemma marginal_lower {n m : ℕ} (I : Instance n m) (hI : I.Valid)
    (hmax : HasGroupWelfareMaxima I)
    (hub : ∀ i y, InCube y → I.value i y ≤ I.value i (fullBundle m))
    (i : Fin n) (π : Equiv.Perm (Fin n)) :
    (if predecessors π i = ∅ then I.value i (fullBundle m) else 0) ≤
      marginalContribution I π i := by
  let S := predecessors π i
  have hi : i ∉ S := by simp [S, predecessors]
  have hf : InCube (fullBundle m) := fun _ => ⟨zero_le_one, le_rfl⟩
  unfold marginalContribution
  change (if S = ∅ then _ else _) ≤ coalitionValue I (insert i S) - coalitionValue I S
  rw [le_sub_iff_add_le]
  unfold coalitionValue
  rw [groupWelfare, groupWelfare, if_neg (insert_nonempty i S).ne_empty]
  apply le_csSup
  · refine ⟨∑ j ∈ insert i S, I.value j (fullBundle m), ?_⟩
    rintro w ⟨y, hy, _, _, rfl⟩
    exact sum_le_sum fun j hj => hub j _ (hy j hj)
  · by_cases hs : S = ∅
    · refine ⟨fun j => if j = i then fullBundle m else 0, ?_, ?_, ?_, ?_⟩
      · simp [hs, hf]
      · intro j hj
        simp [hs] at hj
        simp [hj]
      · simp [hs]
      · simp [hs]
    · obtain ⟨z, hz, hz0, hzsum, hzval⟩ := hmax S _ (nonempty_iff_ne_empty.mpr hs) hf
      have hzi := hz0 i hi
      refine ⟨z, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [hzi]; exact fun _ => ⟨le_rfl, zero_le_one⟩
        · exact hz j hj
      · exact fun j hj => hz0 j fun hj' => hj (mem_insert_of_mem hj')
      · intro e
        simp [sum_insert hi, hzi, hzsum]
      · rw [sum_insert hi, hzi, hI.2, if_neg hs]
        unfold groupWelfare at hzval
        rw [hzval]

theorem solution :
    (∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m,
      I.Valid →
      HasGroupWelfareMaxima I →
      (∀ i y, InCube y → I.value i y ≤ I.value i (fullBundle m)) →
      ∀ (α : ℝ) (x : Allocation n m), IsAllocation x → IsSVF I α x →
        IsEnvyFree I (α * n) x) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, 2 ≤ α →
      ∃ β : ℝ, 1 ≤ β ∧
        let I := envyHardInstance n β
        ∃ x : Allocation n 1, ∃ i j : Fin n,
          Feasible x ∧ IsSVF I α x ∧ i ≠ j ∧
          0 < I.value i (x i) ∧
          (α - 1) * n * I.value i (x i) ≤ I.value i (x j)) := by
  constructor
  · intro n m hn I hI hmax hub α x hx hsvf
    have ha := hsvf.1
    have hα : 0 < α := by linarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨one_le_mul_of_one_le_of_one_le ha hn', fun i j => ?_⟩
    apply le_trans _ (hsvf.2 i)
    rw [mul_comm α, ← div_div]
    apply div_le_div_of_nonneg_right _ hα.le
    apply (div_le_div_of_nonneg_right (hub i _ (hx j)) (by positivity : 0 ≤ (n : ℝ))).trans
    rw [← first_average hn i]
    exact div_le_div_of_nonneg_right (sum_le_sum fun π _ => marginal_lower I hI hmax hub i π)
      (by positivity)
  · intro n hn α ha
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by positivity
    have hα : 0 < α := by linarith
    let I := envyHardInstance n 1
    have val (i : Fin n) (x : Bundle 1) : I.value i x = x 0 := by simp [I, envyHardInstance]
    have coal (S : Finset (Fin n)) (hs : S.Nonempty) : coalitionValue I S = 1 := by
      unfold coalitionValue groupWelfare
      rw [if_neg hs.ne_empty]
      have he : {w : ℝ | ∃ z : Allocation n 1, (∀ i ∈ S, InCube (z i)) ∧
          (∀ i, i ∉ S → z i = 0) ∧ (∀ e, ∑ i ∈ S, z i e = fullBundle 1 e) ∧
          w = ∑ i ∈ S, I.value i (z i)} = {1} := by
        ext w
        constructor
        · rintro ⟨z, _, _, h, rfl⟩
          simp_rw [val]
          exact h 0
        · intro hw
          obtain ⟨j, hj⟩ := hs
          refine ⟨fun k => if k = j then fullBundle 1 else 0, ?_, ?_, ?_, ?_⟩
          · intro k _ e
            by_cases h : k = j <;> simp [h, fullBundle]
          · exact fun k hk => if_neg (show k ≠ j from fun h => hk (h.symm ▸ hj))
          · intro e
            simp [ite_apply, hj, fullBundle]
          · change w = 1 at hw
            simp [val, ite_apply, hj, fullBundle, hw]
      rw [he, csSup_singleton]
    have phi (i : Fin n) : shapleyValue I i = 1 / n := by
      rw [← first_average hn0 i]
      unfold shapleyValue
      congr 1
      apply sum_congr rfl
      intro π _
      unfold marginalContribution
      rw [coal _ (insert_nonempty _ _)]
      split_ifs with h
      · simp [h, coalitionValue, groupWelfare]
      · rw [coal _ (nonempty_iff_ne_empty.mpr h), sub_self]
    let i : Fin n := ⟨1, hn⟩
    let j : Fin n := ⟨0, hn0⟩
    have hij : i ≠ j := by simp [i, j]
    let t := 1 / (n : ℝ) / α
    let x : Allocation n 1 := fun k _ => t + if k = j then 1 - 1 / α else 0
    have ht : 0 < t := by unfold t; positivity
    have hrem : 0 ≤ 1 - 1 / α := sub_nonneg.mpr ((div_le_iff₀ hα).mpr (by linarith))
    have hlo (k : Fin n) (e : Fin 1) : t ≤ x k e := by
      unfold x
      split <;> linarith
    have sumx (e : Fin 1) : ∑ k, x k e = 1 := by
      simp [x, sum_add_distrib, t]
      field_simp
      <;> ring
    refine ⟨1, le_rfl, x, i, j, ⟨?_, sumx⟩, ⟨by linarith, ?_⟩, hij, ?_, ?_⟩
    · intro k e
      refine ⟨ht.le.trans (hlo k e), ?_⟩
      exact (single_le_sum (f := fun l => x l e) (fun l _ => ht.le.trans (hlo l e))
        (mem_univ k)).trans_eq (sumx e)
    · intro k
      change shapleyValue I k / α ≤ I.value k (x k)
      rw [phi, val]
      exact hlo k 0
    · change 0 < I.value i (x i)
      rw [val]
      exact ht.trans_le (hlo i 0)
    · change (α - 1) * n * I.value i (x i) ≤ I.value i (x j)
      rw [val, val]
      have he : (α - 1) * n * t = 1 - 1 / α := by unfold t; field_simp
      simp [x, hij, he, ht.le]
