-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.mass_partial_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:18:21.136756+00:00
-- url     : https://prove2.me/submissions/b2c067b6-a9ec-4975-bbf1-4fe4dd56fb34

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal

namespace BramsonQueueing.Classical
namespace PFpb
noncomputable section

attribute [local instance] Classical.propDecidable

variable {C : Type*} [Fintype C]

def f (D : Station C) (α : C → ℝ≥0∞) (a : C × ℕ × ℕ) : ℝ≥0∞ :=
  D.prob a.1 a.2.1 * D.meanStage a.1 a.2.1 * α a.1

def Pl (D : Station C) (α : C → ℝ≥0∞) (L : List (C × ℕ × ℕ)) : ℝ≥0∞ :=
  ∏ i : Fin L.length, f D α (L.get i) / (D.phi (i.val+1) : ℝ≥0∞)

def hh (D : Station C) (n : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, ((D.phi (i+1) : ℝ≥0∞))⁻¹

theorem mass_eq (D : Station C) (α : C → ℝ≥0∞) (x : D.State) :
    D.mass α x = (D.normalizer α)⁻¹ * Pl D α x.val := rfl

theorem Pl_eq (D : Station C) (α : C → ℝ≥0∞) (L : List (C × ℕ × ℕ)) :
    Pl D α L = (L.map (f D α)).prod * hh D L.length := by
  unfold Pl hh
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
  congr 1
  · simp only [List.get_eq_getElem]
    exact Fin.prod_univ_fun_getElem L (f D α)
  · exact Fin.prod_univ_eq_prod_range (fun i => ((D.phi (i+1) : ℝ≥0∞))⁻¹) L.length

theorem insertAt_eq_insertIdx {A : Type*} :
    ∀ (l : List A) (i : ℕ) (a : A), i ≤ l.length → insertAt l i a = l.insertIdx i a
  | l, 0, a, _ => by simp [insertAt, List.insertIdx_zero]
  | [], i+1, a, h => by simp at h
  | b :: t, i+1, a, h => by
      simp only [List.length_cons] at h
      rw [List.insertIdx_succ_cons, ← insertAt_eq_insertIdx t i a (by omega)]
      simp [insertAt]

theorem length_insertAt {A : Type*} (l : List A) (i : ℕ) (a : A) (h : i ≤ l.length) :
    (insertAt l i a).length = l.length + 1 := by
  simp [insertAt]; omega

theorem Pl_insert (D : Station C) (α : C → ℝ≥0∞) (L : List (C × ℕ × ℕ)) (i : ℕ)
    (a : C × ℕ × ℕ) (hi : i ≤ L.length) :
    Pl D α (insertAt L i a) = Pl D α L * f D α a * ((D.phi (L.length+1) : ℝ≥0∞))⁻¹ := by
  have hp : (insertAt L i a).Perm (a :: L) := by
    unfold insertAt
    rw [List.append_assoc, List.singleton_append]
    have := (List.perm_middle (a := a) (l₁ := L.take i) (l₂ := L.drop i))
    rwa [List.take_append_drop] at this
  rw [Pl_eq, Pl_eq, length_insertAt L i a hi, (hp.map (f D α)).prod_eq]
  unfold hh
  rw [Finset.prod_range_succ]
  simp only [List.map_cons, List.prod_cons]
  ring

theorem Pl_set (D : Station C) (α : C → ℝ≥0∞) (L : List (C × ℕ × ℕ)) (i : ℕ)
    (hi : i < L.length) (b : C × ℕ × ℕ) (hb1 : b.1 = L[i].1) (hb2 : b.2.1 = L[i].2.1) :
    Pl D α (L.set i b) = Pl D α L := by
  rw [Pl_eq, Pl_eq, List.length_set, List.map_set]
  have : f D α b = (L.map (f D α))[i]'(by simpa using hi) := by
    simp [f, hb1, hb2]
  rw [this, List.set_getElem_self]

theorem tsum_state_eq (D : Station C) (L : List (C × ℕ × ℕ)) (hL : ∀ a ∈ L, D.jobValid a)
    (r : ℝ≥0∞) : ∑' y : D.State, (if y.val = L then r else 0) = r := by
  show ∑' y : {l : List (C × ℕ × ℕ) // ∀ a ∈ l, D.jobValid a}, _ = _
  rw [tsum_eq_single (⟨L, hL⟩ : {l : List (C × ℕ × ℕ) // ∀ a ∈ l, D.jobValid a})]
  · simp
  · intro y hy
    rw [if_neg]
    intro h; exact hy (Subtype.ext h)

theorem fin_sum_tsum {n : ℕ} (c : Fin n → ℝ≥0∞) :
    ∑ i, c i = ∑' j : ℕ, if h : j < n then c ⟨j, h⟩ else 0 := by
  rw [Finset.sum_fin_eq_sum_range, tsum_eq_sum]
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [hj]

theorem range_sum_tsum (m : ℕ) (c : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range m, c i = ∑' j : ℕ, if j < m then c j else 0 := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp [hj]
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp [hj]

def r (D : Station C) (x : D.State) (i : Fin x.val.length) : ℝ≥0∞ :=
  (D.delta (i.val+1) x.val.length : ℝ≥0∞) * (D.phi x.val.length : ℝ≥0∞) /
    D.meanStage (x.val.get i).1 (x.val.get i).2.1

theorem valid_get (D : Station C) (x : D.State) (i : Fin x.val.length) :
    D.jobValid (x.val.get i) := x.property _ (List.get_mem _ _)

theorem out_int (D : Station C) (x : D.State) :
    ∑' y, D.node.internal x y =
      ∑ i : Fin x.val.length, (if 1 < (x.val.get i).2.2 then r D x i else 0) := by
  simp only [Station.node]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 1 < (x.val.get i).2.2
  · simp only [h, true_and, if_true]
    refine tsum_state_eq D _ ?_ _
    intro a ha
    rcases List.mem_or_eq_of_mem_set ha with h1 | h1
    · exact x.property a h1
    · subst h1
      have hv := valid_get D x i
      unfold Station.jobValid at hv ⊢
      exact ⟨hv.1, hv.2.1, by simp only; omega, by simp only; omega⟩
  · simp only [List.get_eq_getElem] at h ⊢
    simp [h]

theorem out_rem (D : Station C) (x : D.State) :
    ∑ k, ∑' y, D.node.remove k x y =
      ∑ i : Fin x.val.length, (if (x.val.get i).2.2 = 1 then r D x i else 0) := by
  simp only [Station.node]
  have : ∀ k, ∑' y : D.State, ∑ i : Fin x.val.length,
      (if (x.val.get i).1 = k ∧ (x.val.get i).2.2 = 1 ∧ y.val = x.val.eraseIdx i then
        (D.delta (i.val+1) x.val.length : ℝ≥0∞) * (D.phi x.val.length : ℝ≥0∞) /
          D.meanStage (x.val.get i).1 (x.val.get i).2.1 else 0) =
      ∑ i : Fin x.val.length, (if (x.val.get i).1 = k ∧ (x.val.get i).2.2 = 1 then r D x i else 0) := by
    intro k
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (x.val.get i).1 = k ∧ (x.val.get i).2.2 = 1
    · obtain ⟨hk1, hk2⟩ := h
      subst hk1
      simp only [hk2, true_and, if_true]
      exact tsum_state_eq D _ (fun a ha => x.property a (List.mem_of_mem_eraseIdx ha)) _
    · simp only [h, if_false]
      simp only [← and_assoc, h, false_and, if_false, tsum_zero]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (x.val.get i).1]
  · simp
  · intro k _ hk
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hk h1.symm
  · simp

theorem meanStage_ne_top (D : Station C) (k : C) (s : ℕ) : D.meanStage k s ≠ ⊤ := by
  unfold Station.meanStage; split_ifs <;> simp

theorem meanStage_ne_zero (D : Station C) (hD : D.Valid) (a : C × ℕ × ℕ) (ha : D.jobValid a) :
    D.meanStage a.1 a.2.1 ≠ 0 :=
  (((hD.2.2.2.2.2.2 a.1 ha.1).2.2.1 a.2.1 ha.2.1)).ne'

theorem phi_ne_zero (D : Station C) (hD : D.Valid) (n : ℕ) (hn : 0 < n) :
    (D.phi n : ℝ≥0∞) ≠ 0 := by
  have := hD.2.1 n hn
  simpa using this.ne'

def bump (a : C × ℕ × ℕ) : C × ℕ × ℕ :=
  (a.1, a.2.1, if a.2.2 < a.2.1 then a.2.2 + 1 else a.2.2)

theorem in_int (D : Station C) (α : C → ℝ≥0∞) (x : D.State) :
    ∑' x', Pl D α x'.val * D.node.internal x' x =
      ∑ i : Fin x.val.length,
        (if (x.val.get i).2.2 < (x.val.get i).2.1 then Pl D α x.val * r D x i else 0) := by
  set F : D.State → ℕ → ℝ≥0∞ := fun x' j =>
    if h : j < x'.val.length then Pl D α x'.val *
      (if 1 < (x'.val[j]).2.2 ∧ x.val = x'.val.set j ((x'.val[j]).1, (x'.val[j]).2.1, (x'.val[j]).2.2 - 1)
       then (D.delta (j+1) x'.val.length : ℝ≥0∞) * (D.phi x'.val.length : ℝ≥0∞) /
          D.meanStage (x'.val[j]).1 (x'.val[j]).2.1 else 0) else 0 with hF
  have h1 : ∀ x' : D.State, Pl D α x'.val * D.node.internal x' x = ∑' j, F x' j := by
    intro x'
    simp only [Station.node]
    rw [Finset.mul_sum, fin_sum_tsum]
    rfl
  simp only [h1]
  rw [← ENNReal.tsum_prod (f := F)]
  have hvalid : ∀ i : Fin x.val.length, ∀ a ∈ x.val.set i (bump (x.val.get i)), D.jobValid a := by
    intro i a ha
    rcases List.mem_or_eq_of_mem_set ha with h | h
    · exact x.property a h
    · subst h
      have hv := valid_get D x i
      unfold Station.jobValid at hv ⊢
      unfold bump
      refine ⟨hv.1, hv.2.1, ?_, ?_⟩ <;> split_ifs <;> simp only <;> omega
  let I : Fin x.val.length → D.State × ℕ := fun i => (⟨_, hvalid i⟩, i.val)
  have hI : Function.Injective I := by
    intro i j hij
    exact Fin.ext (congrArg Prod.snd hij)
  rw [← hI.tsum_eq (f := fun p : D.State × ℕ => F p.1 p.2), tsum_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hv := valid_get D x i
    unfold Station.jobValid at hv
    have hlen : (x.val.set i (bump (x.val.get i))).length = x.val.length := List.length_set
    simp only [I, hF]
    rw [dif_pos (by rw [hlen]; exact i.2)]
    simp only [List.getElem_set_self, List.get_eq_getElem] at hv ⊢
    rw [Pl_set D α _ _ i.2 _ (by simp [bump]) (by simp [bump])]
    by_cases hlt : (x.val[i.val]).2.2 < (x.val[i.val]).2.1
    · rw [if_pos hlt, if_pos]
      · simp only [List.length_set, r, List.get_eq_getElem, bump]
      · refine ⟨by simp [bump, hlt]; omega, ?_⟩
        rw [List.set_set]
        have : ((bump x.val[i.val]).1, (bump x.val[i.val]).2.1, (bump x.val[i.val]).2.2 - 1) =
            x.val[i.val] := by
          simp [bump, hlt]
        rw [this, List.set_getElem_self]
    · rw [if_neg hlt, if_neg, mul_zero]
      rintro ⟨-, h2⟩
      have h4 := congrArg (fun a : C × ℕ × ℕ => a.2.2) (List.getElem_of_eq h2 i.2)
      simp only [List.set_set, List.getElem_set_self, bump, if_neg hlt] at h4
      omega
  · intro p hp
    obtain ⟨x', j⟩ := p
    simp only [Function.mem_support, hF] at hp
    by_cases hj : j < x'.val.length
    · rw [dif_pos hj] at hp
      by_cases hc : 1 < (x'.val[j]).2.2 ∧
          x.val = x'.val.set j ((x'.val[j]).1, (x'.val[j]).2.1, (x'.val[j]).2.2 - 1)
      · obtain ⟨hc1, hc2⟩ := hc
        have hjx : j < x.val.length := by rw [hc2, List.length_set]; exact hj
        refine ⟨⟨j, hjx⟩, ?_⟩
        have hv' := x'.property _ (List.getElem_mem hj)
        unfold Station.jobValid at hv'
        have hxj : x.val[j] = ((x'.val[j]).1, (x'.val[j]).2.1, (x'.val[j]).2.2 - 1) := by
          have h3 := List.getElem_of_eq hc2 hjx
          simpa using h3
        refine Prod.ext ?_ rfl
        apply Subtype.ext
        show x.val.set j (bump (x.val.get ⟨j, hjx⟩)) = x'.val
        simp only [List.get_eq_getElem]
        have hb : bump x.val[j] = x'.val[j] := by
          rw [hxj]; unfold bump; simp only
          rw [if_pos (by omega)]
          ext <;> simp; omega
        rw [hb]
        conv_lhs => rw [hc2]
        rw [List.set_set, List.set_getElem_self]
      · rw [if_neg hc, mul_zero] at hp; exact absurd rfl hp
    · rw [dif_neg hj] at hp; exact absurd rfl hp

theorem in_arr (D : Station C) (hD : D.Valid) (α : C → ℝ≥0∞) (x : D.State) :
    ∑' x', Pl D α x'.val * ∑ k, α k * D.node.insert k x' x =
      ∑ i : Fin x.val.length,
        (if (x.val.get i).2.2 = (x.val.get i).2.1 then
          Pl D α x.val * ((D.phi x.val.length : ℝ≥0∞) * (D.beta (i.val+1) x.val.length : ℝ≥0∞) /
            D.meanStage (x.val.get i).1 (x.val.get i).2.1) else 0) := by
  set F : D.State → C → ℕ → ℕ → ℝ≥0∞ := fun x' k s j =>
    if j < x'.val.length + 1 then Pl D α x'.val * (α k * (D.prob k s *
      (if x.val = insertAt x'.val j (k, s, s) then (D.beta (j+1) (x'.val.length+1) : ℝ≥0∞) else 0)))
    else 0 with hF
  have h1 : ∀ x' : D.State, Pl D α x'.val * ∑ k, α k * D.node.insert k x' x =
      ∑' k, ∑' s, ∑' j, F x' k s j := by
    intro x'
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Station.node, range_sum_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => tsum_congr fun j => ?_
    simp only [hF]
    split_ifs <;> simp
  simp only [h1]
  have h2 : ∑' p : D.State × C × ℕ × ℕ, F p.1 p.2.1 p.2.2.1 p.2.2.2 =
      ∑' x', ∑' k, ∑' s, ∑' j, F x' k s j := by
    simp only [ENNReal.tsum_prod']
  rw [← h2]
  have hvalid : ∀ i : Fin x.val.length, ∀ a ∈ x.val.eraseIdx i, D.jobValid a :=
    fun i a ha => x.property a (List.mem_of_mem_eraseIdx ha)
  let I : Fin x.val.length → D.State × C × ℕ × ℕ := fun i =>
    (⟨_, hvalid i⟩, (x.val.get i).1, (x.val.get i).2.1, i.val)
  have hI : Function.Injective I := by
    intro i j hij
    exact Fin.ext (congrArg (fun p : D.State × C × ℕ × ℕ => p.2.2.2) hij)
  rw [← hI.tsum_eq (f := fun p : D.State × C × ℕ × ℕ => F p.1 p.2.1 p.2.2.1 p.2.2.2), tsum_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hv := valid_get D x i
    unfold Station.jobValid at hv
    simp only [List.get_eq_getElem] at hv ⊢
    have hlen : (x.val.eraseIdx i).length + 1 = x.val.length := by
      simp only [List.length_eraseIdx, i.2, if_true]; have := i.2; omega
    have hins : ∀ a, insertAt (x.val.eraseIdx i) i a = (x.val.eraseIdx i).insertIdx i a :=
      fun a => insertAt_eq_insertIdx _ _ _ (by omega)
    simp only [I, hF, hlen, i.2, if_true, hins, List.get_eq_getElem]
    by_cases hvs : (x.val[i.val]).2.2 = (x.val[i.val]).2.1
    · have ha : ((x.val[i.val]).1, (x.val[i.val]).2.1, (x.val[i.val]).2.1) = x.val[i.val] := by
        ext <;> simp [hvs]
      rw [ha, List.insertIdx_eraseIdx_getElem, if_pos rfl, if_pos hvs]
      have hP : Pl D α x.val = Pl D α (x.val.eraseIdx i) * f D α x.val[i.val] *
          ((D.phi x.val.length : ℝ≥0∞))⁻¹ := by
        conv_lhs => rw [← List.insertIdx_eraseIdx_getElem i.2, ← hins]
        rw [Pl_insert _ _ _ _ _ (by omega), hlen]
      have hm0 := meanStage_ne_zero D hD _ hv
      have hmT := meanStage_ne_top D (x.val[i.val]).1 (x.val[i.val]).2.1
      have hφ0 := phi_ne_zero D hD x.val.length (by have := i.2; omega)
      have hφT : (D.phi x.val.length : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      rw [hP]
      unfold f
      simp only [div_eq_mul_inv]
      symm
      calc Pl D α (x.val.eraseIdx i) * (D.prob x.val[i.val].1 x.val[i.val].2.1 *
              D.meanStage x.val[i.val].1 x.val[i.val].2.1 * α x.val[i.val].1) *
              ((D.phi x.val.length : ℝ≥0∞))⁻¹ * ((D.phi x.val.length : ℝ≥0∞) *
              (D.beta (i.val+1) x.val.length : ℝ≥0∞) * (D.meanStage x.val[i.val].1 x.val[i.val].2.1)⁻¹)
          = Pl D α (x.val.eraseIdx i) * (α x.val[i.val].1 * (D.prob x.val[i.val].1 x.val[i.val].2.1 *
              (D.beta (i.val+1) x.val.length : ℝ≥0∞))) *
              (D.meanStage x.val[i.val].1 x.val[i.val].2.1 *
                (D.meanStage x.val[i.val].1 x.val[i.val].2.1)⁻¹) *
              (((D.phi x.val.length : ℝ≥0∞))⁻¹ * (D.phi x.val.length : ℝ≥0∞)) := by ring
        _ = _ := by
          rw [ENNReal.mul_inv_cancel hm0 hmT, ENNReal.inv_mul_cancel hφ0 hφT, mul_one, mul_one]
    · rw [if_neg hvs, if_neg, mul_zero, mul_zero, mul_zero]
      intro hx
      have h4 := congrArg (fun a : C × ℕ × ℕ => a.2.2)
        (List.getElem_of_eq hx i.2)
      simp only [List.getElem_insertIdx_self] at h4
      exact hvs h4
  · intro p hp
    obtain ⟨x', k, s, j⟩ := p
    simp only [Function.mem_support, hF] at hp
    by_cases hj : j < x'.val.length + 1
    · rw [if_pos hj] at hp
      by_cases hc : x.val = insertAt x'.val j (k, s, s)
      · rw [insertAt_eq_insertIdx _ _ _ (by omega)] at hc
        have hjx : j < x.val.length := by
          rw [hc, List.length_insertIdx_of_le_length (by omega)]; omega
        refine ⟨⟨j, hjx⟩, ?_⟩
        have hxj : x.val[j] = (k, s, s) := by
          have := List.getElem_of_eq hc hjx
          rw [this, List.getElem_insertIdx_self]
        simp only [I, List.get_eq_getElem, hxj]
        refine Prod.ext ?_ rfl
        apply Subtype.ext
        show x.val.eraseIdx j = x'.val
        rw [hc, List.eraseIdx_insertIdx_self]
      · rw [if_neg hc] at hp; simp at hp
    · rw [if_neg hj] at hp; exact absurd rfl hp

end
end PFpb

open PFpb in
theorem PFpb_main {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (x : D.State) :
    ∑' x', D.mass α x' * (D.node.internal x' x + ∑ k, α k * D.node.insert k x' x) =
      D.mass α x * ((∑ k, ∑' y, D.node.remove k x y) + ∑' y, D.node.internal x y) := by
  simp only [mass_eq, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hL : ∑' x', Pl D α x'.val * (D.node.internal x' x + ∑ k, α k * D.node.insert k x' x) =
      ∑' x', Pl D α x'.val * D.node.internal x' x +
        ∑' x', Pl D α x'.val * ∑ k, α k * D.node.insert k x' x := by
    rw [← ENNReal.tsum_add]; simp only [mul_add]
  rw [hL, in_int, in_arr D hD, out_rem, out_int, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  have hr : ∀ i : Fin x.val.length, (if (x.val.get i).2.2 = 1 then r D x i else 0) +
      (if 1 < (x.val.get i).2.2 then r D x i else 0) = r D x i := by
    intro i
    have hv := valid_get D x i
    unfold Station.jobValid at hv
    by_cases h : (x.val.get i).2.2 = 1
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  simp only [hr]
  cases hk : D.kelly
  · have hδ : D.delta = D.beta := hD.2.2.2.2.2.1 hk
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv := valid_get D x i
    unfold Station.jobValid at hv
    have hrr : (D.phi x.val.length : ℝ≥0∞) * (D.beta (i.val+1) x.val.length : ℝ≥0∞) /
        D.meanStage (x.val.get i).1 (x.val.get i).2.1 = r D x i := by
      unfold r; rw [hδ, mul_comm (D.phi x.val.length : ℝ≥0∞)]
    rw [hrr]
    by_cases hlt : (x.val.get i).2.2 < (x.val.get i).2.1
    · rw [if_pos hlt, if_neg (by omega), add_zero]
    · rw [if_neg hlt, if_pos (by omega), zero_add]
  · have hjob : ∀ i : Fin x.val.length, (x.val.get i).2.1 = 1 ∧ (x.val.get i).2.2 = 1 := by
      intro i
      have hv := valid_get D x i
      unfold Station.jobValid at hv
      have h1 : (x.val.get i).2.1 = 1 := by
        have := hv.2.1
        simp only [Station.prob, hk, if_true] at this
        by_contra hne
        simp only [List.get_eq_getElem] at hne
        simp [hne] at this
      exact ⟨h1, by omega⟩
    have hL : ∀ i : Fin x.val.length,
        ((if (x.val.get i).2.2 < (x.val.get i).2.1 then Pl D α x.val * r D x i else 0) +
        (if (x.val.get i).2.2 = (x.val.get i).2.1 then
          Pl D α x.val * ((D.phi x.val.length : ℝ≥0∞) * (D.beta (i.val+1) x.val.length : ℝ≥0∞) /
            D.meanStage (x.val.get i).1 (x.val.get i).2.1) else 0)) =
        (Pl D α x.val * (D.phi x.val.length : ℝ≥0∞) * (D.commonMean : ℝ≥0∞)⁻¹) *
          (D.beta (i.val+1) x.val.length : ℝ≥0∞) := by
      intro i
      obtain ⟨h1, h2⟩ := hjob i
      rw [if_neg (by omega), if_pos (by omega), zero_add]
      simp only [Station.meanStage, hk, if_true, div_eq_mul_inv]
      ring
    have hR : ∀ i : Fin x.val.length, Pl D α x.val * r D x i =
        (Pl D α x.val * (D.phi x.val.length : ℝ≥0∞) * (D.commonMean : ℝ≥0∞)⁻¹) *
          (D.delta (i.val+1) x.val.length : ℝ≥0∞) := by
      intro i
      simp only [r, Station.meanStage, hk, if_true, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun i _ => hR i,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rcases Nat.eq_zero_or_pos x.val.length with h0 | hpos
    · have : IsEmpty (Fin x.val.length) := by rw [h0]; infer_instance
      simp
    · rw [Fin.sum_univ_eq_sum_range (fun i => (D.beta (i+1) x.val.length : ℝ≥0∞)),
        Fin.sum_univ_eq_sum_range (fun i => (D.delta (i+1) x.val.length : ℝ≥0∞)),
        ← ENNReal.coe_finset_sum, ← ENNReal.coe_finset_sum, hD.2.2.1 _ hpos, hD.2.2.2.1 _ hpos]

end BramsonQueueing.Classical

open BramsonQueueing.Classical in
theorem solution {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (x : D.State) :
    ∑' x', D.mass α x' * (D.node.internal x' x + ∑ k, α k * D.node.insert k x' x) =
      D.mass α x * ((∑ k, ∑' y, D.node.remove k x y) + ∑' y, D.node.internal x y) :=
  PFpb_main D hD α x
