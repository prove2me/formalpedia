-- Prove2me | solution 1 for PandoraComb.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:54:43.652046+00:00
-- url     : https://prove2.me/submissions/62ce0b5b-f07b-4f43-97c8-3e2bffce1dba

import Definitions.hex_55.hex_c1.Def_PandoraComb_ClosedForms
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

open PandoraComb

namespace PandoraCombL33

variable {ι : Type*} [DecidableEq ι] (v p : ι → ℝ) (c : Finset ι → ℝ)

/-- List-recursive form of `uND` with the conditioning set accumulated in `R`. -/
noncomputable def F : Finset ι → List ι → Finset ι → ℝ
  | _, [], _ => 0
  | R, y :: l, P =>
    if y ∈ P then (p y * v y - marginal c y R) + (1 - p y) * F (insert y R) l P
    else (1 - p y) * F R l P

theorem sum_eq_F (P : Finset ι) (l : List ι) (R0 : Finset ι) :
    (∑ j : Fin l.length,
      if l.get j ∈ P then
        qL p (l.take j) * (p (l.get j) * v (l.get j) -
          marginal c (l.get j) (R0 ∪ ((l.take j).filter (fun i => i ∈ P)).toFinset))
      else 0) = F v p c R0 l P := by
  induction l generalizing R0 with
  | nil => simp [F]
  | cons x l ih =>
    erw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.take_zero, List.take_succ_cons, List.filter_nil,
      List.toFinset_nil, Finset.union_empty]
    simp only [qL, List.map_nil, List.prod_nil, one_mul]
    by_cases hx : x ∈ P
    · have hset : ∀ k, R0 ∪ (List.filter (fun i => decide (i ∈ P)) (x :: List.take k l)).toFinset
          = insert x R0 ∪ (List.filter (fun i => decide (i ∈ P)) (List.take k l)).toFinset := by
        intro k
        rw [List.filter_cons_of_pos (by simpa using hx), List.toFinset_cons]
        ext; simp
      simp only [hset, hx, if_true, F]
      rw [← ih (insert x R0), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.get_eq_getElem, qL, List.map_cons, List.prod_cons]
      split_ifs <;> ring
    · have hset : ∀ k, R0 ∪ (List.filter (fun i => decide (i ∈ P)) (x :: List.take k l)).toFinset
          = R0 ∪ (List.filter (fun i => decide (i ∈ P)) (List.take k l)).toFinset := by
        intro k
        rw [List.filter_cons_of_neg (by simpa using hx)]
      simp only [hset, hx, if_false, F, zero_add]
      rw [← ih R0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.get_eq_getElem, qL, List.map_cons, List.prod_cons]
      split_ifs <;> ring

theorem uND_eq_F (R : Finset ι) (l : List ι) (P T : Finset ι) :
    uND v p c R l P T = F v p c (R ∪ T) l P := by
  unfold uND
  exact sum_eq_F v p c P l (R ∪ T)

theorem F_congr (l : List ι) (P P' : Finset ι) (h : ∀ y ∈ l, y ∈ P ↔ y ∈ P') (R : Finset ι) :
    F v p c R l P = F v p c R l P' := by
  induction l generalizing R with
  | nil => rfl
  | cons y l ih =>
    have h' : ∀ z ∈ l, z ∈ P ↔ z ∈ P' := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [F, h y (List.mem_cons_self), ih h']

theorem marginal_anti (hsub : SubsamplingSM.Offline.IsSubmodular c) (x : ι) (S S' : Finset ι)
    (hS : S ⊆ S') (hx : x ∉ S') : marginal c x S' ≤ marginal c x S := by
  unfold marginal; exact hsub S S' x hS hx

theorem D_bound (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsub : SubsamplingSM.Offline.IsSubmodular c)
    (x : ι) (l : List ι) (hl : l.Nodup) (hxl : x ∉ l) (R B : Finset ι) (hxR : x ∉ R)
    (hB : B ⊆ l.toFinset) :
    F v p c (insert x R) l B - F v p c R l B ≤ marginal c x R - marginal c x (R ∪ B) := by
  induction l generalizing R B with
  | nil =>
    have : B = ∅ := by simpa using hB
    subst this; simp [F]
  | cons y l ih =>
    have hxl' : x ∉ l := fun h => hxl (List.mem_cons_of_mem _ h)
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hyl : y ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hxB : x ∉ B := fun h => hxl (by simpa using hB h)
    have hK : 0 ≤ marginal c x R - marginal c x (R ∪ B) := by
      have := marginal_anti c hsub x R (R ∪ B) Finset.subset_union_left
        (by simp [hxR, hxB]); linarith
    have h1 := (hp y).1; have h2 := (hp y).2
    by_cases hy : y ∈ B
    · have hB' : B.erase y ⊆ l.toFinset := by
        intro z hz
        have hz1 := Finset.ne_of_mem_erase hz
        have := hB (Finset.mem_of_mem_erase hz)
        simp at this; simp; tauto
      have hc1 := F_congr v p c l B (B.erase y)
        (fun z hz => by
          have : z ≠ y := fun h => hyl (h ▸ hz)
          simp [this]) (insert y (insert x R))
      have hc2 := F_congr v p c l B (B.erase y)
        (fun z hz => by
          have : z ≠ y := fun h => hyl (h ▸ hz)
          simp [this]) (insert y R)
      have hIH := ih hl' hxl' (insert y R) (B.erase y) (by simp [hxR, hxy]) hB'
      have hcomm : insert y (insert x R) = insert x (insert y R) := Finset.insert_comm _ _ _
      have hU : insert y R ∪ B.erase y = R ∪ B := by
        ext z; simp; constructor
        · rintro (h | h | ⟨_, h⟩) <;> [exact Or.inr (h ▸ hy); exact Or.inl h; exact Or.inr h]
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · by_cases hzy : z = y
            · exact Or.inl hzy
            · exact Or.inr (Or.inr ⟨hzy, h⟩)
      rw [hU] at hIH
      have hK' : 0 ≤ marginal c x (insert y R) - marginal c x (R ∪ B) := by
        have := marginal_anti c hsub x (insert y R) (R ∪ B)
          (by intro z hz; simp at hz ⊢; rcases hz with h | h; exact Or.inr (h ▸ hy); exact Or.inl h)
          (by simp [hxR, hxB]); linarith
      simp only [F, hy, if_true]
      rw [hc1, hc2, hcomm]
      have hid : marginal c y R - marginal c y (insert x R) + marginal c x (insert y R)
          = marginal c x R := by
        simp only [marginal]; rw [Finset.insert_comm]; ring
      set a := F v p c (insert x (insert y R)) l (B.erase y)
      set b := F v p c (insert y R) l (B.erase y)
      have : (1 - p y) * (a - b) ≤ marginal c x (insert y R) - marginal c x (R ∪ B) := by
        calc (1 - p y) * (a - b)
            ≤ (1 - p y) * (marginal c x (insert y R) - marginal c x (R ∪ B)) :=
              mul_le_mul_of_nonneg_left hIH (by linarith)
          _ ≤ marginal c x (insert y R) - marginal c x (R ∪ B) := by nlinarith
      nlinarith
    · have hB' : B ⊆ l.toFinset := by
        intro z hz
        have := hB hz
        simp at this; simp
        rcases this with h | h
        · exact absurd (h ▸ hz) hy
        · exact h
      have hIH := ih hl' hxl' R B hxR hB'
      simp only [F, hy, if_false]
      have : (1 - p y) * (F v p c (insert x R) l B - F v p c R l B)
          ≤ (1 - p y) * (marginal c x R - marginal c x (R ∪ B)) :=
        mul_le_mul_of_nonneg_left hIH (by linarith)
      nlinarith

theorem main (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsub : SubsamplingSM.Offline.IsSubmodular c)
    (l : List ι) (hl : l.Nodup) (R A B : Finset ι) (hAB : Disjoint A B)
    (hcover : A ∪ B = l.toFinset) (hR : Disjoint R l.toFinset) :
    F v p c R l (A ∪ B) ≤ F v p c (R ∪ B) l A + F v p c R l B := by
  induction l generalizing R A B with
  | nil =>
    have hA : A = ∅ := by
      have : A ⊆ ∅ := by rw [← List.toFinset_nil, ← hcover]; exact Finset.subset_union_left
      simpa using this
    have hB : B = ∅ := by
      have : B ⊆ ∅ := by rw [← List.toFinset_nil, ← hcover]; exact Finset.subset_union_right
      simpa using this
    subst hA hB; simp [F]
  | cons x l ih =>
    have hxl : x ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hxR : x ∉ R := fun h => Finset.disjoint_left.mp hR h (by simp)
    have hR' : Disjoint (insert x R) l.toFinset := by
      rw [Finset.disjoint_insert_left]
      exact ⟨by simpa using hxl, Finset.disjoint_of_subset_right
        (by intro z; simp; tauto) hR⟩
    have hx : x ∈ A ∪ B := by rw [hcover]; simp
    have h1 := (hp x).1; have h2 := (hp x).2
    have cg : ∀ (P P' : Finset ι), (∀ z, z ≠ x → (z ∈ P ↔ z ∈ P')) → ∀ S,
        F v p c S l P = F v p c S l P' := fun P P' h S =>
      F_congr v p c l P P' (fun z hz => h z (fun e => hxl (e ▸ hz))) S
    have hcov' : ∀ (P Q : Finset ι), P ∪ Q = (x :: l).toFinset → x ∉ P →
        P ∪ Q.erase x = l.toFinset := by
      intro P Q h hxP
      ext z
      have := congrArg (z ∈ ·) h
      simp at this ⊢
      by_cases hz : z = x
      · subst hz; simp [hxP, hxl]
      · simp [hz] at this ⊢; tauto
    by_cases hxB : x ∈ B
    · have hxA : x ∉ A := Finset.disjoint_right.mp hAB hxB
      have hIH := ih hl' (insert x R) A (B.erase x)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAB)
        (hcov' A B hcover hxA) hR'
      rw [cg (A ∪ B.erase x) (A ∪ B) (fun z hz => by simp [hz]),
        cg (B.erase x) B (fun z hz => by simp [hz])] at hIH
      have hU : insert x R ∪ B.erase x = R ∪ B := by
        ext z; simp
        by_cases hz : z = x
        · subst hz; simp [hxB]
        · simp [hz]
      rw [hU, cg A A (fun _ _ => Iff.rfl)] at hIH
      have hxAB : x ∈ A ∪ B := hx
      simp only [F, hxAB, hxA, hxB, if_true, if_false]
      have := mul_le_mul_of_nonneg_left hIH (by linarith : (0:ℝ) ≤ 1 - p x)
      nlinarith
    · have hxA : x ∈ A := by simpa [hxB] using hx
      have hIH := ih hl' (insert x R) (A.erase x) B
        (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAB)
        (by rw [Finset.union_comm]; exact hcov' B A (by rw [Finset.union_comm]; exact hcover) hxB)
        hR'
      rw [cg (A.erase x ∪ B) (A ∪ B) (fun z hz => by simp [hz]),
        cg (A.erase x) A (fun z hz => by simp [hz])] at hIH
      have hBl : B ⊆ l.toFinset := by
        intro z hz
        have : z ∈ (x :: l).toFinset := hcover ▸ Finset.mem_union_right _ hz
        simp at this ⊢
        rcases this with h | h
        · exact absurd (h ▸ hz) hxB
        · exact h
      have hD := D_bound v p c hp hsub x l hl' hxl R B hxR hBl
      have hK : 0 ≤ marginal c x R - marginal c x (R ∪ B) := by
        have := marginal_anti c hsub x R (R ∪ B) Finset.subset_union_left
          (by simp [hxR, hxB]); linarith
      have hins : insert x (R ∪ B) = insert x R ∪ B := by
        ext; simp
      simp only [F, hx, hxA, hxB, if_true, if_false]
      rw [hins]
      have e1 := mul_le_mul_of_nonneg_left hIH (by linarith : (0:ℝ) ≤ 1 - p x)
      have e2 := mul_le_mul_of_nonneg_left hD (by linarith : (0:ℝ) ≤ 1 - p x)
      nlinarith

end PandoraCombL33

theorem solution {ι : Type*} [DecidableEq ι] (v p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (c : Finset ι → ℝ) (hc0 : c ∅ = 0) (hmono : Monotone c)
    (hsub : SubsamplingSM.Offline.IsSubmodular c) (R : Finset ι) (l : List ι) (hl : l.Nodup)
    (A B : Finset ι) (hAB : Disjoint A B) (hcover : A ∪ B = l.toFinset)
    (hR : Disjoint R l.toFinset) :
    PandoraComb.uND v p c R l l.toFinset ∅ ≤
      PandoraComb.uND v p c R l A B + PandoraComb.uND v p c R l B ∅ := by
  rw [PandoraCombL33.uND_eq_F, PandoraCombL33.uND_eq_F, PandoraCombL33.uND_eq_F,
    Finset.union_empty, ← hcover]
  exact PandoraCombL33.main v p c hp hsub l hl R A B hAB hcover hR
