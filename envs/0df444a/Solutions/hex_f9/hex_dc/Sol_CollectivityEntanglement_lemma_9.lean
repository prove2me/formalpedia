-- Prove2me | solution 1 for CollectivityEntanglement.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:14:16.427328+00:00
-- url     : https://prove2.me/submissions/fc10a1cc-ba01-4742-b894-a376894d2a84

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- signed displacement realizing the coordinate distance -/
def sdisp (bc : BC) (ℓ : ℕ) (a x : Fin ℓ) : ℤ :=
  match bc with
  | BC.open_ => (x : ℤ) - a
  | BC.periodic =>
      if Nat.dist a x ≤ ℓ - Nat.dist a x then (x : ℤ) - a
      else if (x : ℕ) < a then (x : ℤ) + ℓ - a else (x : ℤ) - ℓ - a

lemma sdisp_inj (bc : BC) (ℓ : ℕ) (a : Fin ℓ) : Function.Injective (sdisp bc ℓ a) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  cases bc with
  | open_ => simp only [sdisp] at h; omega
  | periodic =>
    simp only [sdisp, Nat.dist] at h
    split_ifs at h <;> omega

lemma sdisp_bound (bc : BC) (ℓ : ℕ) (a x : Fin ℓ) :
    -(coordDist bc ℓ a x : ℤ) ≤ sdisp bc ℓ a x ∧ sdisp bc ℓ a x ≤ coordDist bc ℓ a x ∧
      (sdisp bc ℓ a x = coordDist bc ℓ a x ∨ sdisp bc ℓ a x = -(coordDist bc ℓ a x : ℤ)) := by
  have hx := x.isLt
  have ha := a.isLt
  cases bc with
  | open_ => simp only [sdisp, coordDist, Nat.dist]; omega
  | periodic =>
    simp only [sdisp, coordDist, Nat.dist]
    split_ifs <;> omega

lemma coord_ball_card (bc : BC) (ℓ : ℕ) (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun x => coordDist bc ℓ a x ≤ r)).card ≤ 2 * r + 1 := by
  have h := Finset.card_le_card_of_injOn (sdisp bc ℓ a)
    (s := Finset.univ.filter (fun x => coordDist bc ℓ a x ≤ r)) (t := Finset.Icc (-(r : ℤ)) r)
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have := sdisp_bound bc ℓ a x
      omega)
    ((sdisp_inj bc ℓ a).injOn)
  rw [Int.card_Icc] at h
  omega

lemma coord_sphere_card (bc : BC) (ℓ : ℕ) (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun x => coordDist bc ℓ a x = r)).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (sdisp bc ℓ a)
    (s := Finset.univ.filter (fun x => coordDist bc ℓ a x = r)) (t := {(r : ℤ), -(r : ℤ)})
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have := sdisp_bound bc ℓ a x
      omega)
    ((sdisp_inj bc ℓ a).injOn)
  exact h.trans (Finset.card_le_two)

lemma coordDist_le_dist (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (k : Fin D) :
    coordDist bc ℓ (x k) (y k) ≤ dist bc x y :=
  Finset.single_le_sum (f := fun k => coordDist bc ℓ (x k) (y k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

lemma coordDist_self (bc : BC) (ℓ : ℕ) (a : Fin ℓ) : coordDist bc ℓ a a = 0 := by
  cases bc <;> simp [coordDist, Nat.dist]

lemma coordDist_le (bc : BC) (ℓ : ℕ) (a b : Fin ℓ) : coordDist bc ℓ a b ≤ ℓ - 1 := by
  have ha := a.isLt
  have hb := b.isLt
  cases bc <;> simp only [coordDist, Nat.dist] <;> omega

lemma dist_pos (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (h : x ≠ y) : 1 ≤ dist bc x y := by
  by_contra h'
  push Not at h'
  have h0 : dist bc x y = 0 := by omega
  apply h
  funext k
  have hk := coordDist_le_dist bc x y k
  rw [h0] at hk
  have hk0 : coordDist bc ℓ (x k) (y k) = 0 := by omega
  have hx := (x k).isLt
  have hy := (y k).isLt
  apply Fin.ext
  cases bc <;> simp only [coordDist, Nat.dist] at hk0 <;> omega

lemma dist_le (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : dist bc x y ≤ D * (ℓ - 1) := by
  unfold dist
  calc ∑ k, coordDist bc ℓ (x k) (y k) ≤ ∑ _k : Fin D, (ℓ - 1) :=
        Finset.sum_le_sum (fun k _ => coordDist_le bc ℓ (x k) (y k))
    _ = D * (ℓ - 1) := by simp

/-- the ℓ¹ ball is inside the ℓ^∞ ball: `#{j : r_{ij} ≤ r} ≤ (2r+1)^D` -/
lemma ball_card (bc : BC) {D ℓ : ℕ} (i : Site D ℓ) (r : ℕ) :
    (Finset.univ.filter (fun j => dist bc i j ≤ r)).card ≤ (2 * r + 1) ^ D := by
  have hsub : Finset.univ.filter (fun j => dist bc i j ≤ r) ⊆
      Fintype.piFinset (fun k => Finset.univ.filter (fun x => coordDist bc ℓ (i k) x ≤ r)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Fintype.mem_piFinset]
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (coordDist_le_dist bc i j k).trans hj
  calc (Finset.univ.filter (fun j => dist bc i j ≤ r)).card
      ≤ (Fintype.piFinset (fun k => Finset.univ.filter
          (fun x => coordDist bc ℓ (i k) x ≤ r))).card := Finset.card_le_card hsub
    _ = ∏ k, (Finset.univ.filter (fun x => coordDist bc ℓ (i k) x ≤ r)).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin D, (2 * r + 1) := Finset.prod_le_prod' (fun k _ => coord_ball_card bc ℓ (i k) r)
    _ = (2 * r + 1) ^ D := by simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- the ℓ^∞ distance -/
def linf (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : ℕ := Finset.univ.sup (fun k => coordDist bc ℓ (x k) (y k))

lemma linf_le_dist (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : linf bc x y ≤ dist bc x y :=
  Finset.sup_le (fun k _ => coordDist_le_dist bc x y k)

lemma dist_le_linf (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : dist bc x y ≤ D * linf bc x y := by
  unfold dist
  calc ∑ k, coordDist bc ℓ (x k) (y k) ≤ ∑ _k : Fin D, linf bc x y :=
        Finset.sum_le_sum (fun k _ => Finset.le_sup (f := fun k => coordDist bc ℓ (x k) (y k))
          (Finset.mem_univ k))
    _ = D * linf bc x y := by simp

lemma linf_lt (bc : BC) {D ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x y : Site D ℓ) : linf bc x y < ℓ := by
  have : linf bc x y ≤ ℓ - 1 := Finset.sup_le (fun k _ => coordDist_le bc ℓ (x k) (y k))
  omega

lemma linf_pos (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (h : x ≠ y) : 1 ≤ linf bc x y := by
  have h1 := dist_pos bc x y h
  have h2 := dist_le_linf bc x y
  by_contra h3
  push Not at h3
  have : linf bc x y = 0 := by omega
  rw [this, mul_zero] at h2
  omega

/-- `#{j : ‖j − i‖_∞ = r} ≤ 2D(2r+1)^{D−1}` -/
lemma linf_sphere_card (bc : BC) {D ℓ : ℕ} (hD : 1 ≤ D) (i : Site D ℓ) (r : ℕ) :
    (Finset.univ.filter (fun j => linf bc i j = r)).card ≤ D * (2 * (2 * r + 1) ^ (D - 1)) := by
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set T : Fin D → Finset (Site D ℓ) := fun k => Fintype.piFinset (fun k' =>
    if k' = k then Finset.univ.filter (fun x => coordDist bc ℓ (i k') x = r)
    else Finset.univ.filter (fun x => coordDist bc ℓ (i k') x ≤ r)) with hT
  have hsub : Finset.univ.filter (fun j => linf bc i j = r) ⊆ Finset.univ.biUnion T := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun k => coordDist bc ℓ (i k) (j k))
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [hT, Fintype.mem_piFinset]
    intro k'
    have hle : coordDist bc ℓ (i k') (j k') ≤ r := by
      rw [← hj]
      exact Finset.le_sup (f := fun k => coordDist bc ℓ (i k) (j k)) (Finset.mem_univ k')
    split_ifs with hkk
    · subst hkk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hj]
      exact hk.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hle
  have hcardT : ∀ k, (T k).card ≤ 2 * (2 * r + 1) ^ (D - 1) := by
    intro k
    rw [hT, Fintype.card_piFinset]
    calc ∏ k', (if k' = k then Finset.univ.filter (fun x => coordDist bc ℓ (i k') x = r)
          else Finset.univ.filter (fun x => coordDist bc ℓ (i k') x ≤ r)).card
        ≤ ∏ k' : Fin D, (if k' = k then 2 else 2 * r + 1) := by
          apply Finset.prod_le_prod' (fun k' _ => ?_)
          split_ifs
          · exact coord_sphere_card bc ℓ (i k') r
          · exact coord_ball_card bc ℓ (i k') r
      _ = 2 * (2 * r + 1) ^ (D - 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have h1 : (Finset.univ.filter (fun k' : Fin D => k' = k)).card = 1 := by
            rw [Finset.filter_eq' Finset.univ k]; simp
          have h2 : (Finset.univ.filter (fun k' : Fin D => ¬ k' = k)).card = D - 1 := by
            rw [Finset.filter_ne' Finset.univ k, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]
          rw [h1, h2, pow_one]
  calc (Finset.univ.filter (fun j => linf bc i j = r)).card
      ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ k, (T k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin D, 2 * (2 * r + 1) ^ (D - 1) := Finset.sum_le_sum (fun k _ => hcardT k)
    _ = D * (2 * (2 * r + 1) ^ (D - 1)) := by simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- the offset of a coordinate relative to a corner `c`, modulo `L` -/
def offs (L : ℕ) (c a : ℕ) : ℕ := (a + L - c) % L

lemma offs_eq (L c a : ℕ) (ha : a < L) (hc : c < L) :
    offs L c a = if c ≤ a then a - c else a + L - c := by
  unfold offs
  split_ifs with h
  · have : a + L - c = (a - c) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma offs_lt (L c a : ℕ) (ha : a < L) (hc : c < L) : offs L c a < L := by
  rw [offs_eq L c a ha hc]; split_ifs <;> omega

lemma offs_inj (L c : ℕ) (hc : c < L) (a b : ℕ) (ha : a < L) (hb : b < L)
    (h : offs L c a = offs L c b) : a = b := by
  rw [offs_eq L c a ha hc, offs_eq L c b hb hc] at h
  split_ifs at h <;> omega

/-- an offset cube of side `m` in the periodic box -/
def IsOffCube {D L : ℕ} (B : Finset (Site D L)) (m : ℕ) (c : Fin D → ℕ) : Prop :=
  m ≤ L ∧ (∀ k, c k < L) ∧ ∀ x : Site D L, x ∈ B ↔ ∀ k, offs L (c k) (x k) < m

lemma isCube_offCube (bc : BC) {D L : ℕ} (B : Finset (Site D L)) (m : ℕ) (hm : m ≤ L) (hm1 : 1 ≤ m)
    (h : IsCube bc B m) : ∃ c, IsOffCube B m c := by
  cases bc with
  | open_ =>
    obtain ⟨c, hc, hB⟩ := h
    refine ⟨c, hm, fun k => by have := hc k; omega, fun x => ?_⟩
    rw [hB x]
    apply forall_congr'
    intro k
    have hxk := (x k).isLt
    have hck : c k < L := by have := hc k; omega
    rw [offs_eq L (c k) (x k) hxk hck]
    have := hc k
    split_ifs <;> omega
  | periodic =>
    obtain ⟨_, c, hB⟩ := h
    refine ⟨fun k => (c k : ℕ), hm, fun k => (c k).isLt, fun x => ?_⟩
    rw [hB x]
    rfl

lemma cubeBlock_mem {D m L Lc : ℕ} (hm : 1 ≤ m) (v : Site D Lc) (x : Site D L) :
    x ∈ cubeBlock (L := L) m v ↔ ∀ k, m * (v k : ℕ) ≤ (x k : ℕ) ∧ (x k : ℕ) < m * (v k : ℕ) + m := by
  unfold cubeBlock
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro k
  constructor
  · intro h
    constructor
    · have := Nat.div_mul_le_self (x k : ℕ) m
      rw [h] at this; linarith
    · have := Nat.lt_div_mul_add (a := (x k : ℕ)) (b := m) (by omega)
      rw [h] at this; linarith
  · rintro ⟨h1, h2⟩
    apply Nat.div_eq_of_lt_le
    · linarith
    · rw [Nat.succ_mul]; linarith

lemma cubeBlock_offCube {D m Lc : ℕ} (hm : 1 ≤ m) (hLc : 1 ≤ Lc) (v : Site D Lc) :
    IsOffCube (cubeBlock (L := m * Lc) m v) m (fun k => m * (v k : ℕ)) := by
  have hle : ∀ k, m * (v k : ℕ) + m ≤ m * Lc := by
    intro k
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (v k).isLt)
    rw [Nat.mul_succ] at this
    exact this
  have hmL : m ≤ m * Lc := by
    have := Nat.mul_le_mul_left m hLc; rwa [Nat.mul_one] at this
  refine ⟨hmL, fun k => by show m * (v k : ℕ) < m * Lc; have := hle k; omega, fun x => ?_⟩
  rw [cubeBlock_mem hm v x]
  apply forall_congr'
  intro k
  have hxk := (x k).isLt
  have hk := hle k
  rw [offs_eq (m * Lc) (m * (v k : ℕ)) (x k) hxk (by omega)]
  split_ifs <;> omega

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- the offset vector of a site -/
def offv {D L : ℕ} (c : Fin D → ℕ) (x : Site D L) : Fin D → ℕ := fun k => offs L (c k) (x k)

lemma offv_injOn {D L : ℕ} (c : Fin D → ℕ) (hc : ∀ k, c k < L) (S : Finset (Site D L)) :
    Set.InjOn (offv c) (S : Set (Site D L)) := by
  intro x _ y _ h
  funext k
  apply Fin.ext
  exact offs_inj L (c k) (hc k) _ _ (x k).isLt (y k).isLt (congrFun h k)

lemma prod_ite_one {D : ℕ} (k : Fin D) (a b : ℕ) :
    ∏ k' : Fin D, (if k' = k then a else b) = a * b ^ (D - 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun k' : Fin D => k' = k)).card = 1 := by
    rw [Finset.filter_eq' Finset.univ k]; simp
  have h2 : (Finset.univ.filter (fun k' : Fin D => ¬ k' = k)).card = D - 1 := by
    rw [Finset.filter_ne' Finset.univ k, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, pow_one]

lemma offCube_card {D L : ℕ} (B : Finset (Site D L)) (m : ℕ) (c : Fin D → ℕ) (hB : IsOffCube B m c) :
    B.card ≤ m ^ D := by
  obtain ⟨_, hc, hmem⟩ := hB
  have := Finset.card_le_card_of_injOn (offv c) (s := B)
    (t := Fintype.piFinset (fun _ : Fin D => Finset.range m))
    (by
      intro x hx
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
      exact fun k => (hmem x).mp hx k)
    (offv_injOn c hc B)
  rw [Fintype.card_piFinset] at this
  simpa using this

/-- the modular core: deep points of the cube have their `s`-neighbourhood inside -/
lemma offs_near (L c a x s m : ℕ) (ha : a < L) (hx : x < L) (hc : c < L) (hmL : m ≤ L)
    (hd : coordDist BC.periodic L ⟨a, ha⟩ ⟨x, hx⟩ ≤ s) (h1 : s ≤ offs L c a)
    (h2 : offs L c a + s < m) : offs L c x < m := by
  rw [offs_eq L c a ha hc] at h1 h2
  rw [offs_eq L c x hx hc]
  simp only [coordDist, Nat.dist] at hd
  split_ifs at h1 h2 ⊢ <;> omega

lemma offCube_bad_card {D L : ℕ} (B : Finset (Site D L)) (m : ℕ) (c : Fin D → ℕ)
    (hB : IsOffCube B m c) (s : ℕ) :
    (B.filter (fun i => ∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s)).card ≤ D * (2 * s * m ^ (D - 1)) := by
  obtain ⟨hmL, hc, hmem⟩ := hB
  set P : Fin D → Site D L → Prop := fun k i => offs L (c k) (i k) < s ∨ m ≤ offs L (c k) (i k) + s
    with hP
  have hsub : B.filter (fun i => ∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s) ⊆
      Finset.univ.biUnion (fun k => B.filter (P k)) := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiB, j, hjB, hlinf⟩ := hi
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    apply hjB
    rw [hmem j]
    intro k
    have hk := hcon k (Finset.mem_univ k)
    simp only [Finset.mem_filter, hP, not_and, not_or, not_lt] at hk
    obtain ⟨hk1, hk2⟩ := hk hiB
    have hd : coordDist BC.periodic L (i k) (j k) ≤ s :=
      (Finset.le_sup (f := fun k => coordDist BC.periodic L (i k) (j k)) (Finset.mem_univ k)).trans hlinf
    exact offs_near L (c k) (i k) (j k) s m (i k).isLt (j k).isLt (hc k) hmL hd hk1 (by omega)
  have hk : ∀ k, (B.filter (P k)).card ≤ 2 * s * m ^ (D - 1) := by
    intro k
    set T : Finset ℕ := (Finset.range s ∪ Finset.Ico (m - s) m) with hT
    have := Finset.card_le_card_of_injOn (offv c) (s := B.filter (P k))
      (t := Fintype.piFinset (fun k' : Fin D => if k' = k then T else Finset.range m))
      (by
        intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
        simp only [Finset.mem_coe, Fintype.mem_piFinset]
        intro k'
        have hxm := (hmem x).mp hx.1 k'
        split_ifs with hkk
        · subst hkk
          simp only [hT, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, offv]
          rcases hx.2 with h | h
          · left; exact h
          · right; constructor <;> omega
        · simp only [Finset.mem_range, offv]; exact hxm)
      (offv_injOn c hc _)
    rw [Fintype.card_piFinset] at this
    have hprod : ∏ k' : Fin D, (if k' = k then T else Finset.range m).card ≤
        ∏ k' : Fin D, (if k' = k then 2 * s else m) := by
      apply Finset.prod_le_prod' (fun k' _ => ?_)
      split_ifs
      · calc T.card ≤ (Finset.range s).card + (Finset.Ico (m - s) m).card := Finset.card_union_le _ _
          _ ≤ 2 * s := by simp only [Finset.card_range, Nat.card_Ico]; omega
      · simp
    rw [prod_ite_one] at hprod
    exact this.trans hprod
  calc (B.filter (fun i => ∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s)).card
      ≤ (Finset.univ.biUnion (fun k => B.filter (P k))).card := Finset.card_le_card hsub
    _ ≤ ∑ k, (B.filter (P k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin D, 2 * s * m ^ (D - 1) := Finset.sum_le_sum (fun k _ => hk k)
    _ = D * (2 * s * m ^ (D - 1)) := by simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- the number of points of `B` within `ℓ^∞` distance `s` of the complement -/
noncomputable def Nbd {D L : ℕ} (B : Finset (Site D L)) (s : ℕ) : ℕ :=
  (B.filter (fun i => ∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s)).card

/-- **key counting lemma**: pair sums over `B × T`, `T ⊆ Bᶜ`, by `ℓ^∞` shells -/
lemma pair_sum_le {D L : ℕ} (hD : 1 ≤ D) (B T : Finset (Site D L)) (hT : ∀ j ∈ T, j ∉ B) (S : ℕ)
    (hS : ∀ i ∈ B, ∀ j ∈ T, linf BC.periodic i j ≤ S) (a : ℝ) (ha : 0 ≤ a) :
    ∑ i ∈ B, ∑ j ∈ T, ((dist BC.periodic i j : ℝ) ^ (-a)) ≤
      ∑ s ∈ Finset.Icc 1 S, (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-a) * (Nbd B s : ℝ) := by
  -- step 1: compare with the ℓ^∞ distance
  have step1 : ∀ i ∈ B, ∑ j ∈ T, ((dist BC.periodic i j : ℝ) ^ (-a)) ≤
      ∑ j ∈ T, ((linf BC.periodic i j : ℝ) ^ (-a)) := by
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hne : i ≠ j := fun h => hT j hj (h ▸ hi)
    have h1 : (1 : ℝ) ≤ (linf BC.periodic i j : ℝ) := by exact_mod_cast linf_pos BC.periodic i j hne
    have h2 : (linf BC.periodic i j : ℝ) ≤ (dist BC.periodic i j : ℝ) := by
      exact_mod_cast linf_le_dist BC.periodic i j
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
  -- step 2: fiberwise in the ℓ^∞ distance
  have step2 : ∀ i ∈ B, ∑ j ∈ T, ((linf BC.periodic i j : ℝ) ^ (-a)) ≤
      ∑ s ∈ Finset.Icc 1 S, (if (∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s) then
        (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-a) else 0) := by
    intro i hi
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => linf BC.periodic i j) (t := Finset.Icc 1 S)]
    · apply Finset.sum_le_sum
      intro s hs
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
        nsmul_eq_mul]
      split_ifs with hex
      · have hc : ((T.filter (fun j => linf BC.periodic i j = s)).card : ℝ) ≤
            (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) := by
          have h1 : (T.filter (fun j => linf BC.periodic i j = s)).card ≤
              (Finset.univ.filter (fun j => linf BC.periodic i j = s)).card :=
            Finset.card_le_card (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2)
          have h2 := h1.trans (linf_sphere_card BC.periodic hD i s)
          exact_mod_cast h2
        exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have : T.filter (fun j => linf BC.periodic i j = s) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro j hj
          rw [Finset.mem_filter] at hj
          exact hex ⟨j, hT j hj.1, le_of_eq hj.2⟩
        rw [this]; simp
    · intro j hj
      have hne : i ≠ j := fun h => hT j hj (h ▸ hi)
      rw [Finset.mem_Icc]
      exact ⟨linf_pos BC.periodic i j hne, hS i hi j hj⟩
  calc ∑ i ∈ B, ∑ j ∈ T, ((dist BC.periodic i j : ℝ) ^ (-a))
      ≤ ∑ i ∈ B, ∑ s ∈ Finset.Icc 1 S, (if (∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s) then
        (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-a) else 0) :=
        Finset.sum_le_sum (fun i hi => (step1 i hi).trans (step2 i hi))
    _ = ∑ s ∈ Finset.Icc 1 S, ∑ i ∈ B, (if (∃ j, j ∉ B ∧ linf BC.periodic i j ≤ s) then
        (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-a) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nbd]
        ring

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- `Σ_{k<m} (k+1)^{-p} ≤ m^{1-p}/(1-p)` -/
lemma sum_rpow_neg_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (1 - p) := by
  induction m with
  | zero => simp [Real.zero_rpow (by linarith : (1 - p) ≠ 0)]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hq : 0 < 1 - p := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    -- concavity: m^{1-p} ≤ (m+1)^{1-p} - (1-p)(m+1)^{-p}
    have key : (m : ℝ) ^ (1 - p) ≤ ((m : ℝ) + 1) ^ (1 - p) - (1 - p) * ((m : ℝ) + 1) ^ (-p) := by
      have hs : -1 ≤ -1 / ((m : ℝ) + 1) := by
        rw [neg_div, neg_le_neg_iff, div_le_one hm1]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      have hb := rpow_one_add_le_one_add_mul_self hs (le_of_lt hq) (by linarith : 1 - p ≤ 1)
      have e1 : (1 + -1 / ((m : ℝ) + 1)) = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
      rw [e1, Real.div_rpow (Nat.cast_nonneg m) hm1.le] at hb
      have hpos : 0 < ((m : ℝ) + 1) ^ (1 - p) := Real.rpow_pos_of_pos hm1 _
      have e2 : ((m : ℝ) + 1) ^ (-p) = ((m : ℝ) + 1) ^ (1 - p) / ((m : ℝ) + 1) := by
        rw [show (-p) = (1 - p) - 1 by ring, Real.rpow_sub hm1, Real.rpow_one]
      rw [div_le_iff₀ hpos] at hb
      rw [e2]
      have : ((m : ℝ) + 1) ^ (1 - p) * (1 + (1 - p) * (-1 / ((m : ℝ) + 1))) =
          ((m : ℝ) + 1) ^ (1 - p) - (1 - p) * (((m : ℝ) + 1) ^ (1 - p) / ((m : ℝ) + 1)) := by
        field_simp
        ring
      nlinarith [this]
    push_cast
    calc ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-p) + ((m : ℝ) + 1) ^ (-p)
        ≤ (m : ℝ) ^ (1 - p) / (1 - p) + ((m : ℝ) + 1) ^ (-p) := by linarith [ih]
      _ ≤ ((m : ℝ) + 1) ^ (1 - p) / (1 - p) := by
        rw [div_add' _ _ _ hq.ne', div_le_div_iff_of_pos_right hq]
        linarith [key]

/-- the farthest-point induction: `Σ_{j∈S} r_{ij}^{-γ} ≤ 3^γ Σ_{k<|S|} (k+1)^{-γ/D}` -/
lemma sum_dist_rpow_le (bc : BC) {D ℓ : ℕ} (hD : 1 ≤ D) (γ : ℝ) (hγ : 0 ≤ γ) (i : Site D ℓ)
    (S : Finset (Site D ℓ)) (hiS : i ∉ S) :
    ∑ j ∈ S, ((dist bc i j : ℕ) : ℝ) ^ (-γ) ≤
      (3 : ℝ) ^ γ * ∑ k ∈ Finset.range S.card, ((k : ℝ) + 1) ^ (-(γ / D)) := by
  induction S using Finset.induction_on_max_value (f := fun j => dist bc i j) with
  | empty => simp
  | insert a s has hmax ih =>
    have his : i ∉ s := fun h => hiS (Finset.mem_insert_of_mem h)
    have hai : a ≠ i := fun h => hiS (h ▸ Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ, mul_add]
    have hda : 1 ≤ dist bc i a := dist_pos bc i a (Ne.symm hai)
    set da := dist bc i a with hdadef
    -- all of `insert a s` lies in the ball of radius `da`
    have hsub : insert a s ⊆ Finset.univ.filter (fun j => dist bc i j ≤ da) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hj with h | h
      · rw [h]
      · exact hmax j h
    have hcard : s.card + 1 ≤ (2 * da + 1) ^ D := by
      have := (Finset.card_le_card hsub).trans (ball_card bc i da)
      rwa [Finset.card_insert_of_notMem has] at this
    have hcardR : ((s.card : ℝ) + 1) ≤ (3 * (da : ℝ)) ^ D := by
      have h1 : ((s.card + 1 : ℕ) : ℝ) ≤ (((2 * da + 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at h1
      have h2 : (2 * (da : ℝ) + 1) ^ D ≤ (3 * (da : ℝ)) ^ D := by
        apply pow_le_pow_left₀ (by positivity)
        have : (1 : ℝ) ≤ da := by exact_mod_cast hda
        linarith
      linarith
    have hdaR : (1 : ℝ) ≤ (da : ℝ) := by exact_mod_cast hda
    have hterm : ((da : ℕ) : ℝ) ^ (-γ) ≤ (3 : ℝ) ^ γ * ((s.card : ℝ) + 1) ^ (-(γ / D)) := by
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have hpow : ((s.card : ℝ) + 1) ^ (γ / D) ≤ (3 * (da : ℝ)) ^ γ := by
        have := Real.rpow_le_rpow (by positivity) hcardR (div_nonneg hγ hDpos.le)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hDpos.ne'] at this
        exact this
      have hpos1 : 0 < ((s.card : ℝ) + 1) ^ (γ / D) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
      have h3 : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
      have hda' : 0 < (da : ℝ) ^ γ := Real.rpow_pos_of_pos (by linarith) _
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      calc ((da : ℝ) ^ γ)⁻¹ = (3 : ℝ) ^ γ * ((3 : ℝ) ^ γ * (da : ℝ) ^ γ)⁻¹ := by
            field_simp
        _ ≤ (3 : ℝ) ^ γ * (((s.card : ℝ) + 1) ^ (γ / D))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 hpow) h3.le
    have := ih his
    linarith

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma sum_Icc_eq_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, f s = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma H1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (1 - p) := by
  rw [sum_Icc_eq_range (fun s => (s : ℝ) ^ (-p))]
  have := sum_rpow_neg_le p hp0 hp1 m
  simpa using this

lemma bern_key (κ x : ℝ) (hκ : 0 < κ) (hx : 1 ≤ x) :
    κ * (x + 1) ^ (-(1 + κ)) ≤ x ^ (-κ) - (x + 1) ^ (-κ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  -- reduce to `(1 + 1/x)^κ ≥ 1 + κ/(x+1)`
  have key : 1 + κ / (x + 1) ≤ (1 + 1 / x) ^ κ := by
    rcases le_or_gt 1 κ with h1 | h1
    · have hb := one_add_mul_self_le_rpow_one_add (s := 1 / x) (by
        have : 0 ≤ 1 / x := by positivity
        linarith) h1
      have : κ / (x + 1) ≤ κ * (1 / x) := by
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ hκ.le
        exact one_div_le_one_div_of_le hx0 (by linarith)
      linarith
    · set z := x / (x + 1) with hz
      have hz0 : 0 < z := by positivity
      have hz1 : z ≤ 1 := by rw [hz, div_le_one hx1]; linarith
      have hb := rpow_one_add_le_one_add_mul_self (s := z - 1) (by linarith) hκ.le h1.le
      have e1 : (1 + (z - 1)) = z := by ring
      rw [e1] at hb
      have e2 : (1 + 1 / x) = z⁻¹ := by rw [hz]; field_simp
      rw [e2, Real.inv_rpow hz0.le]
      have hzκ : 0 < z ^ κ := Real.rpow_pos_of_pos hz0 _
      have e3 : z - 1 = -(1 / (x + 1)) := by rw [hz]; field_simp; ring
      rw [e3] at hb
      have ha : κ * (1 / (x + 1)) < 1 := by
        have : 1 / (x + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hx1 (by norm_num)]; linarith
        nlinarith
      rw [le_inv_comm₀ (by positivity) hzκ]
      calc z ^ κ ≤ 1 + κ * -(1 / (x + 1)) := hb
        _ ≤ (1 + κ / (x + 1))⁻¹ := by
          rw [le_inv_comm₀ (by nlinarith) (by positivity)]
          rw [inv_eq_one_div, le_div_iff₀ (by nlinarith)]
          have : κ / (x + 1) = κ * (1 / (x + 1)) := by ring
          rw [this]
          nlinarith [sq_nonneg (κ * (1 / (x + 1)))]
  -- now multiply out
  have hxk : 0 < x ^ (-κ) := Real.rpow_pos_of_pos hx0 _
  have e4 : (1 + 1 / x) ^ κ = (x + 1) ^ κ * x ^ (-κ) := by
    rw [show (1 + 1 / x) = (x + 1) * x⁻¹ by field_simp, Real.mul_rpow hx1.le (by positivity),
      Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
  have e5 : (x + 1) ^ (-(1 + κ)) = (x + 1) ^ (-κ) / (x + 1) := by
    rw [show (-(1 + κ)) = -κ - 1 by ring, Real.rpow_sub hx1, Real.rpow_one]
  rw [e4] at key
  rw [e5]
  have hp : 0 < (x + 1) ^ (-κ) := Real.rpow_pos_of_pos hx1 _
  have e6 : (x + 1) ^ κ * (x + 1) ^ (-κ) = 1 := by
    rw [← Real.rpow_add hx1, add_neg_cancel, Real.rpow_zero]
  -- key: 1 + κ/(x+1) ≤ (x+1)^κ x^{-κ}; multiply by (x+1)^{-κ}
  have := mul_le_mul_of_nonneg_left key hp.le
  rw [show (x + 1) ^ (-κ) * ((x + 1) ^ κ * x ^ (-κ)) = ((x + 1) ^ κ * (x + 1) ^ (-κ)) * x ^ (-κ) by ring,
    e6, one_mul, mul_add, mul_one] at this
  have e7 : (x + 1) ^ (-κ) * (κ / (x + 1)) = κ * ((x + 1) ^ (-κ) / (x + 1)) := by ring
  linarith

lemma H2 (κ : ℝ) (hκ : 0 < κ) (m : ℕ) (hm : 1 ≤ m) (S : ℕ) :
    ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ)) ≤ (m : ℝ) ^ (-κ) / κ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have strong : ∀ S, m ≤ S → ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ)) ≤
      ((m : ℝ) ^ (-κ) - (S : ℝ) ^ (-κ)) / κ := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base => simp
    | succ S hS ih =>
      rw [Finset.sum_Ioc_succ_top hS]
      have hSR : (1 : ℝ) ≤ S := by have : (m : ℝ) ≤ S := by exact_mod_cast hS
                                   linarith
      have hb := bern_key κ S hκ hSR
      push_cast
      rw [le_div_iff₀ hκ] at ih ⊢
      rw [add_mul]
      have : (S + 1 : ℝ) ^ (-(1 + κ)) * κ = κ * (S + 1 : ℝ) ^ (-(1 + κ)) := by ring
      linarith
  rcases le_or_gt m S with h | h
  · have := strong S h
    have hpos : 0 ≤ (S : ℝ) ^ (-κ) / κ := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hκ.le
    calc _ ≤ ((m : ℝ) ^ (-κ) - (S : ℝ) ^ (-κ)) / κ := this
      _ ≤ (m : ℝ) ^ (-κ) / κ := by rw [sub_div]; linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hκ.le

lemma H3 (S : ℕ) : ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ (-(1 : ℝ)) ≤ 1 + Real.log S := by
  rw [sum_Icc_eq_range (fun s => (s : ℝ) ^ (-(1 : ℝ)))]
  have h := harmonic_le_one_add_log S
  have e : ((harmonic S : ℚ) : ℝ) = ∑ k ∈ Finset.range S, ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
    unfold harmonic
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.rpow_neg_one]
  rw [← e]
  exact h

lemma H4 (e : ℝ) (he : 0 ≤ e) (S : ℕ) :
    ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ e ≤ (S : ℝ) ^ (1 + e) := by
  calc ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ e ≤ ∑ _s ∈ Finset.Icc 1 S, (S : ℝ) ^ e := by
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_Icc] at hs
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hs.2) he
    _ = (S : ℝ) * (S : ℝ) ^ e := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ = (S : ℝ) ^ (1 + e) := by
        rcases Nat.eq_zero_or_pos S with h0 | h0
        · subst h0; simp [Real.zero_rpow (by linarith : (1 + e) ≠ 0)]
        · rw [Real.rpow_add (by exact_mod_cast h0), Real.rpow_one]

lemma split_sum (S m : ℕ) (g N : ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) (M1 c2 : ℝ)
    (hN1 : ∀ s, N s ≤ M1) (hN2 : ∀ s, N s ≤ c2 * s) (hN0 : ∀ s, 0 ≤ N s) :
    ∑ s ∈ Finset.Icc 1 S, g s * N s ≤
      c2 * ∑ s ∈ Finset.Icc 1 m, g s * s + M1 * ∑ s ∈ Finset.Ioc m S, g s := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 S) (fun s => s ≤ m)]
  have hc2 : ∀ s, 0 ≤ c2 * s → True := fun _ _ => trivial
  apply add_le_add
  · calc ∑ s ∈ (Finset.Icc 1 S).filter (fun s => s ≤ m), g s * N s
        ≤ ∑ s ∈ (Finset.Icc 1 S).filter (fun s => s ≤ m), c2 * (g s * s) := by
          apply Finset.sum_le_sum; intro s _
          have := mul_le_mul_of_nonneg_left (hN2 s) (hg s)
          linarith
      _ ≤ ∑ s ∈ Finset.Icc 1 m, c2 * (g s * s) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
            omega
          · intro s _ _
            have h1 := hN0 s
            have h2 := hN2 s
            have : 0 ≤ c2 * s := le_trans h1 h2
            have : 0 ≤ g s * s := mul_nonneg (hg s) (Nat.cast_nonneg _)
            rcases le_or_gt 0 c2 with hc | hc
            · positivity
            · rcases Nat.eq_zero_or_pos s with hs0 | hs0
              · subst hs0; simp
              · have : c2 * s < 0 := mul_neg_of_neg_of_pos hc (by exact_mod_cast hs0)
                linarith
      _ = c2 * ∑ s ∈ Finset.Icc 1 m, g s * s := by rw [Finset.mul_sum]
  · calc ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ s ≤ m), g s * N s
        ≤ ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ s ≤ m), M1 * g s := by
          apply Finset.sum_le_sum; intro s _
          have := mul_le_mul_of_nonneg_left (hN1 s) (hg s)
          linarith
      _ ≤ ∑ s ∈ Finset.Ioc m S, M1 * g s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hs ⊢
            omega
          · intro s _ _
            have h1 := hN0 s
            have h2 := hN1 s
            exact mul_nonneg (le_trans h1 h2) (hg s)
      _ = M1 * ∑ s ∈ Finset.Ioc m S, g s := by rw [Finset.mul_sum]

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- `Φ(m,S) := 2D m^{D-1} Σ_{s≤m} s^{D-2α} + m^D Σ_{m<s≤S} s^{D-1-2α}` -/
noncomputable def Phi (D : ℕ) (α : ℝ) (m S : ℕ) : ℝ :=
  2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ ((D : ℝ) - 2 * α) +
    (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α)

lemma A2_nonneg (D : ℕ) (α : ℝ) (m S : ℕ) :
    0 ≤ ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) :=
  Finset.sum_nonneg (fun s _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma pow_mul_rpow (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (e : ℝ) :
    (m : ℝ) ^ k * (m : ℝ) ^ e = (m : ℝ) ^ ((k : ℝ) + e) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.rpow_add hm0, Real.rpow_natCast]

/-- the `Ioc m S` sum is bounded by the full `Icc 1 S` sum -/
lemma Ioc_le_Icc (m S : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ s ∈ Finset.Ioc m S, f s ≤ ∑ s ∈ Finset.Icc 1 S, f s := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hs ⊢; omega
  · intro s _ _; exact hf s

/-- regime `2α < D` -/
lemma P1 (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα : 2 * α < D) (m S : ℕ) (hm : 1 ≤ m) :
    Phi D α m S ≤ 2 * D * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) +
      (1 + 1 / ((D : ℝ) - 2 * α)) * ((m : ℝ) ^ D * (S : ℝ) ^ ((D : ℝ) - 2 * α)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he : 0 < (D : ℝ) - 2 * α := by linarith
  unfold Phi
  have h1 := H4 ((D : ℝ) - 2 * α) he.le m
  have h2 : ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) ≤
      (1 + 1 / ((D : ℝ) - 2 * α)) * (S : ℝ) ^ ((D : ℝ) - 2 * α) := by
    refine (Ioc_le_Icc m S _ (fun s => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    have hS0 : 0 ≤ (S : ℝ) ^ ((D : ℝ) - 2 * α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rcases le_or_gt 0 ((D : ℝ) - 1 - 2 * α) with h | h
    · have := H4 _ h S
      rw [show 1 + ((D : ℝ) - 1 - 2 * α) = (D : ℝ) - 2 * α by ring] at this
      have : 0 ≤ 1 / ((D : ℝ) - 2 * α) * (S : ℝ) ^ ((D : ℝ) - 2 * α) := by positivity
      linarith
    · have h3 : ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) ≤
          (S : ℝ) ^ ((D : ℝ) - 2 * α) / ((D : ℝ) - 2 * α) := by
        have := H1 (2 * α + 1 - D) (by linarith) (by linarith) S
        have e1 : -(2 * α + 1 - (D : ℝ)) = (D : ℝ) - 1 - 2 * α := by ring
        have e2 : 1 - (2 * α + 1 - (D : ℝ)) = (D : ℝ) - 2 * α := by ring
        rw [e1, e2] at this; exact this
      have h4 : (S : ℝ) ^ ((D : ℝ) - 2 * α) / ((D : ℝ) - 2 * α) ≤
          (1 + 1 / ((D : ℝ) - 2 * α)) * (S : ℝ) ^ ((D : ℝ) - 2 * α) := by
        rw [div_eq_mul_one_div, mul_comm]
        have : 0 ≤ (S : ℝ) ^ ((D : ℝ) - 2 * α) := hS0
        nlinarith
      exact h3.trans h4
  have hA : 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ ((D : ℝ) - 2 * α) ≤
      2 * D * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
    calc 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ ((D : ℝ) - 2 * α)
        ≤ 2 * D * (m : ℝ) ^ (D - 1) * (m : ℝ) ^ (1 + ((D : ℝ) - 2 * α)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * D * ((m : ℝ) ^ (D - 1) * (m : ℝ) ^ (1 + ((D : ℝ) - 2 * α))) := by ring
      _ = 2 * D * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
          rw [pow_mul_rpow m hm]
          congr 2
          push_cast [Nat.cast_sub hD]
          ring
  have hB : (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) ≤
      (m : ℝ) ^ D * ((1 + 1 / ((D : ℝ) - 2 * α)) * (S : ℝ) ^ ((D : ℝ) - 2 * α)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- regime `2α = D` -/
lemma P2 (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα : 2 * α = D) (m S : ℕ) (hm : 1 ≤ m) :
    Phi D α m S ≤ 2 * D * (m : ℝ) ^ D +
      (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 : ℝ)) := by
  unfold Phi
  have e1 : (D : ℝ) - 2 * α = 0 := by linarith
  have e2 : (D : ℝ) - 1 - 2 * α = -1 := by linarith
  rw [e1, e2]
  have h1 := H4 0 le_rfl m
  simp only [Real.rpow_zero, add_zero, Real.rpow_one] at h1
  have : 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (1 : ℝ) ≤ 2 * D * (m : ℝ) ^ D := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have : (m : ℝ) ^ (D - 1) * ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) ^ D := by
      rw [show m + 1 - 1 = m by omega, ← pow_succ]; congr 1; omega
    nlinarith [this]
  simp only [Real.rpow_zero]
  linarith

lemma Ioc_double_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ Finset.Ioc m (2 * m), (s : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc ∑ s ∈ Finset.Ioc m (2 * m), (s : ℝ) ^ (-(1 : ℝ)) ≤ ∑ _s ∈ Finset.Ioc m (2 * m), (1 / (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_Ioc] at hs
        rw [Real.rpow_neg_one]
        have : (m : ℝ) ≤ s := by exact_mod_cast hs.1.le
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le hm0 this
    _ = 1 := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * m - m = m by omega]
        field_simp

/-- regime `D < 2α < D + 1` -/
lemma P3 (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα1 : (D : ℝ) < 2 * α) (hα2 : 2 * α < D + 1) (m S : ℕ)
    (hm : 1 ≤ m) :
    Phi D α m S ≤ (2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) *
      (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set κ := 2 * α - D with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκ1 : κ < 1 := by rw [hκ]; linarith
  unfold Phi
  have e1 : (D : ℝ) - 2 * α = -κ := by rw [hκ]; ring
  have e2 : (D : ℝ) - 1 - 2 * α = -(1 + κ) := by rw [hκ]; ring
  rw [e1, e2]
  have h1 := H1 κ hκ0.le hκ1 m
  have h2 := H2 κ hκ0 m hm S
  have hA : 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-κ) ≤
      2 * D / (1 - κ) * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
    calc 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-κ)
        ≤ 2 * D * (m : ℝ) ^ (D - 1) * ((m : ℝ) ^ (1 - κ) / (1 - κ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * D / (1 - κ) * ((m : ℝ) ^ (D - 1) * (m : ℝ) ^ (1 - κ)) := by ring
      _ = 2 * D / (1 - κ) * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
          rw [pow_mul_rpow m hm]
          congr 2
          rw [hκ]; push_cast [Nat.cast_sub hD]; ring
  have hB : (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ)) ≤
      1 / κ * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
    calc (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ))
        ≤ (m : ℝ) ^ D * ((m : ℝ) ^ (-κ) / κ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / κ * ((m : ℝ) ^ D * (m : ℝ) ^ (-κ)) := by ring
      _ = 1 / κ * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
          rw [pow_mul_rpow m hm]; congr 2; rw [hκ]; ring
  have e3 : (D : ℝ) + 1 - 2 * α = 1 - κ := by rw [hκ]; ring
  rw [e3]
  linarith

/-- regime `2α = D + 1` -/
lemma P4 (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα : 2 * α = D + 1) (m S : ℕ) (hm : 1 ≤ m) :
    Phi D α m S ≤ (2 * D + 1) * ((m : ℝ) ^ (D - 1) * (1 + Real.log m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Phi
  have e1 : (D : ℝ) - 2 * α = -1 := by linarith
  have e2 : (D : ℝ) - 1 - 2 * α = -(1 + 1) := by linarith
  rw [e1, e2]
  have h1 := H3 m
  have h2 := H2 1 one_pos m hm S
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hB : (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + 1 : ℝ)) ≤ (m : ℝ) ^ (D - 1) := by
    calc (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + 1 : ℝ))
        ≤ (m : ℝ) ^ D * ((m : ℝ) ^ (-(1 : ℝ)) / 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (m : ℝ) ^ (D - 1) := by
          have hp : (m : ℝ) ^ D = (m : ℝ) ^ (D - 1) * m := by
            rw [← pow_succ]; congr 1; omega
          rw [div_one, Real.rpow_neg_one, hp]
          field_simp
  have hA : 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-(1 : ℝ)) ≤
      2 * D * ((m : ℝ) ^ (D - 1) * (1 + Real.log m)) := by
    calc _ ≤ 2 * D * (m : ℝ) ^ (D - 1) * (1 + Real.log m) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have : (m : ℝ) ^ (D - 1) ≤ (m : ℝ) ^ (D - 1) * (1 + Real.log m) := by
    have : 0 ≤ (m : ℝ) ^ (D - 1) := by positivity
    nlinarith
  nlinarith

/-- regime `2α > D + 1` -/
lemma P5 (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα : (D : ℝ) + 1 < 2 * α) (m S : ℕ) (hm : 1 ≤ m) :
    Phi D α m S ≤ (2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D)) * (m : ℝ) ^ (D - 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set κ := 2 * α - D with hκ
  have hκ1 : 1 < κ := by rw [hκ]; linarith
  unfold Phi
  have e1 : (D : ℝ) - 2 * α = -κ := by rw [hκ]; ring
  have e2 : (D : ℝ) - 1 - 2 * α = -(1 + κ) := by rw [hκ]; ring
  rw [e1, e2]
  -- first sum: `Σ_{s≤m} s^{-κ} ≤ 1 + 1/(κ-1)`
  have h1 : ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-κ) ≤ 1 + 1 / (κ - 1) := by
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Ioc 1 m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have := H2 (κ - 1) (by linarith) 1 le_rfl m
    rw [show (-(1 + (κ - 1))) = -κ by ring] at this
    simp only [Nat.cast_one, Real.one_rpow] at this ⊢
    linarith
  have h2 := H2 κ (by linarith) m hm S
  have hA : 2 * D * (m : ℝ) ^ (D - 1) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (-κ) ≤
      2 * D * (1 + 1 / (κ - 1)) * (m : ℝ) ^ (D - 1) := by
    calc _ ≤ 2 * D * (m : ℝ) ^ (D - 1) * (1 + 1 / (κ - 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hB : (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ)) ≤ 1 / κ * (m : ℝ) ^ (D - 1) := by
    calc (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m S, (s : ℝ) ^ (-(1 + κ))
        ≤ (m : ℝ) ^ D * ((m : ℝ) ^ (-κ) / κ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / κ * ((m : ℝ) ^ D * (m : ℝ) ^ (-κ)) := by ring
      _ ≤ 1 / κ * (m : ℝ) ^ (D - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_mul_rpow m hm, ← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hm1
          push_cast [Nat.cast_sub hD]
          linarith
  have e3 : 2 * α - D - 1 = κ - 1 := by rw [hκ]
  rw [e3]
  linarith

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma pair_sum_Phi {D L : ℕ} (hD : 1 ≤ D) (B T : Finset (Site D L)) (m : ℕ) (c : Fin D → ℕ)
    (hB : IsOffCube B m c) (hm : 1 ≤ m) (hT : ∀ j ∈ T, j ∉ B) (S : ℕ)
    (hS : ∀ i ∈ B, ∀ j ∈ T, linf BC.periodic i j ≤ S) (α : ℝ) (hα : 0 ≤ α) :
    ∑ i ∈ B, ∑ j ∈ T, ((dist BC.periodic i j : ℝ) ^ (-(2 * α))) ≤
      2 * D * (3 : ℝ) ^ (D - 1) * Phi D α m S := by
  have h1 := pair_sum_le hD B T hT S hS (2 * α) (by linarith)
  refine h1.trans ?_
  have hterm : ∀ s ∈ Finset.Icc 1 S, (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-(2 * α)) *
      (Nbd B s : ℝ) ≤ 2 * D * (3 : ℝ) ^ (D - 1) * ((s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) * (Nbd B s : ℝ)) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.1
    have hs0 : (0 : ℝ) < s := by linarith
    have hpow : (2 * (s : ℝ) + 1) ^ (D - 1) ≤ (3 : ℝ) ^ (D - 1) * (s : ℝ) ^ (D - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have he : (s : ℝ) ^ (D - 1) * (s : ℝ) ^ (-(2 * α)) = (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0]
      congr 1; push_cast [Nat.cast_sub hD]; ring
    have hN : (0 : ℝ) ≤ Nbd B s := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ (s : ℝ) ^ (-(2 * α)) := Real.rpow_nonneg hs0.le _
    calc (D * (2 * (2 * (s : ℝ) + 1) ^ (D - 1))) * (s : ℝ) ^ (-(2 * α)) * (Nbd B s : ℝ)
        ≤ (D * (2 * ((3 : ℝ) ^ (D - 1) * (s : ℝ) ^ (D - 1)))) * (s : ℝ) ^ (-(2 * α)) * (Nbd B s : ℝ) := by
          gcongr
      _ = 2 * D * (3 : ℝ) ^ (D - 1) * (((s : ℝ) ^ (D - 1) * (s : ℝ) ^ (-(2 * α))) * (Nbd B s : ℝ)) := by ring
      _ = _ := by rw [he]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcard := offCube_card B m c hB
  have hsplit := split_sum S m (fun s => (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α)) (fun s => (Nbd B s : ℝ))
    (fun s => Real.rpow_nonneg (Nat.cast_nonneg _) _) ((m : ℝ) ^ D) (2 * D * (m : ℝ) ^ (D - 1))
    (fun s => by
      have : Nbd B s ≤ m ^ D := (Finset.card_filter_le _ _).trans hcard
      exact_mod_cast this)
    (fun s => by
      have := offCube_bad_card B m c hB s
      have h2 : (Nbd B s : ℝ) ≤ ((D * (2 * s * m ^ (D - 1)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      linarith)
    (fun s => Nat.cast_nonneg _)
  refine hsplit.trans (le_of_eq ?_)
  unfold Phi
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [Finset.mem_Icc] at hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have : (s : ℝ) ^ ((D : ℝ) - 1 - 2 * α) * (s : ℝ) = (s : ℝ) ^ ((D : ℝ) - 2 * α) := by
    rw [show ((D : ℝ) - 2 * α) = ((D : ℝ) - 1 - 2 * α) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
  rw [this]

/-- Minkowski: `√(Σ(a+b)²) ≤ √(Σa²) + √(Σb²)` -/
lemma minkowski {κ : Type*} (P : Finset κ) (a b : κ → ℝ) :
    Real.sqrt (∑ x ∈ P, (a x + b x) ^ 2) ≤ Real.sqrt (∑ x ∈ P, a x ^ 2) + Real.sqrt (∑ x ∈ P, b x ^ 2) := by
  have hA : 0 ≤ ∑ x ∈ P, a x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hB : 0 ≤ ∑ x ∈ P, b x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P a b
  have hab : ∑ x ∈ P, a x * b x ≤ Real.sqrt (∑ x ∈ P, a x ^ 2) * Real.sqrt (∑ x ∈ P, b x ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ x ∈ P, (a x + b x) ^ 2 =
      ∑ x ∈ P, a x ^ 2 + 2 * ∑ x ∈ P, a x * b x + ∑ x ∈ P, b x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  calc Real.sqrt (∑ x ∈ P, (a x + b x) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ x ∈ P, a x ^ 2) + Real.sqrt (∑ x ∈ P, b x ^ 2)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
        linarith
    _ = Real.sqrt (∑ x ∈ P, a x ^ 2) + Real.sqrt (∑ x ∈ P, b x ^ 2) :=
        Real.sqrt_sq (by positivity)

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- number of Moore pairs between `B` and `T` -/
noncomputable def mooreCount (bc : BC) {D L : ℕ} (B T : Finset (Site D L)) : ℝ :=
  ∑ i ∈ B, ((T.filter (fun j => IsMoore bc i j)).card : ℝ)

lemma sqSum_split (bc : BC) {D L : ℕ} (α μ0 : ℝ) (hα : 0 ≤ α) (hμ0 : 1 ≤ μ0)
    (B T : Finset (Site D L)) (hT : ∀ j ∈ T, j ∉ B) :
    sqSum bc α μ0 B T ≤ Real.sqrt (∑ i ∈ B, ∑ j ∈ T, ((dist bc i j : ℝ) ^ (-(2 * α)))) +
      (μ0 - 1) * Real.sqrt (mooreCount bc B T) := by
  unfold sqSum mooreCount
  rw [← Finset.sum_product' (f := fun i j => muW bc μ0 i j ^ 2 * ((dist bc i j : ℝ) ^ (-(2 * α)))),
    ← Finset.sum_product' (f := fun i j => ((dist bc i j : ℝ) ^ (-(2 * α))))]
  set a : Site D L × Site D L → ℝ := fun p => ((dist bc p.1 p.2 : ℝ) ^ (-α)) with ha
  set b : Site D L × Site D L → ℝ := fun p => (muW bc μ0 p.1 p.2 - 1) * ((dist bc p.1 p.2 : ℝ) ^ (-α))
    with hb
  have hpos : ∀ p ∈ B ×ˢ T, (1 : ℝ) ≤ (dist bc p.1 p.2 : ℝ) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h => hT p.2 hp.2 (h ▸ hp.1)
    exact_mod_cast dist_pos bc p.1 p.2 hne
  have hsq : ∀ p ∈ B ×ˢ T, ((dist bc p.1 p.2 : ℝ) ^ (-α)) ^ 2 = (dist bc p.1 p.2 : ℝ) ^ (-(2 * α)) := by
    intro p _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  have e1 : ∑ p ∈ B ×ˢ T, muW bc μ0 p.1 p.2 ^ 2 * ((dist bc p.1 p.2 : ℝ) ^ (-(2 * α))) =
      ∑ p ∈ B ×ˢ T, (a p + b p) ^ 2 := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [ha, hb]
    rw [← hsq p hp]
    ring
  have e2 : ∑ p ∈ B ×ˢ T, ((dist bc p.1 p.2 : ℝ) ^ (-(2 * α))) = ∑ p ∈ B ×ˢ T, a p ^ 2 := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [ha]; rw [hsq p hp]
  have e3 : ∑ p ∈ B ×ˢ T, b p ^ 2 ≤ (μ0 - 1) ^ 2 * ∑ i ∈ B, ((T.filter (fun j => IsMoore bc i j)).card : ℝ) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    have h1 : (1 : ℝ) ≤ (dist bc i j : ℝ) := hpos (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
    have hr : ((dist bc i j : ℝ) ^ (-α)) ^ 2 ≤ 1 := by
      have : (dist bc i j : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have h0 : 0 ≤ (dist bc i j : ℝ) ^ (-α) := Real.rpow_nonneg (by linarith) _
      nlinarith
    simp only [hb]
    unfold muW
    split_ifs with hM
    · rw [mul_pow]; push_cast
      have : 0 ≤ (μ0 - 1) ^ 2 := sq_nonneg _
      nlinarith
    · simp
  rw [e1, e2]
  refine (minkowski _ a b).trans ?_
  apply add_le_add le_rfl
  calc Real.sqrt (∑ p ∈ B ×ˢ T, b p ^ 2)
      ≤ Real.sqrt ((μ0 - 1) ^ 2 * ∑ i ∈ B, ((T.filter (fun j => IsMoore bc i j)).card : ℝ)) :=
        Real.sqrt_le_sqrt e3
    _ = (μ0 - 1) * Real.sqrt (∑ i ∈ B, ((T.filter (fun j => IsMoore bc i j)).card : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

lemma linf_ball_one_card {D L : ℕ} (i : Site D L) :
    (Finset.univ.filter (fun j => linf BC.periodic i j ≤ 1)).card ≤ 3 ^ D := by
  have hsub : Finset.univ.filter (fun j => linf BC.periodic i j ≤ 1) ⊆
      Fintype.piFinset (fun k => Finset.univ.filter (fun x => coordDist BC.periodic L (i k) x ≤ 1)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Fintype.mem_piFinset]
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.le_sup (f := fun k => coordDist BC.periodic L (i k) (j k)) (Finset.mem_univ k)).trans hj
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = ∏ k, (Finset.univ.filter (fun x => coordDist BC.periodic L (i k) x ≤ 1)).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin D, 3 := Finset.prod_le_prod' (fun k _ => coord_ball_card BC.periodic L (i k) 1)
    _ = 3 ^ D := by simp

lemma mooreCount_le {D L : ℕ} (B T : Finset (Site D L)) (m : ℕ) (c : Fin D → ℕ)
    (hB : IsOffCube B m c) (hT : ∀ j ∈ T, j ∉ B) :
    mooreCount BC.periodic B T ≤ 2 * D * (3 : ℝ) ^ D * (m : ℝ) ^ (D - 1) := by
  unfold mooreCount
  have hi : ∀ i ∈ B, ((T.filter (fun j => IsMoore BC.periodic i j)).card : ℝ) ≤
      if (∃ j, j ∉ B ∧ linf BC.periodic i j ≤ 1) then (3 : ℝ) ^ D else 0 := by
    intro i _
    split_ifs with hex
    · have h1 : (T.filter (fun j => IsMoore BC.periodic i j)).card ≤
          (Finset.univ.filter (fun j => linf BC.periodic i j ≤ 1)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Finset.sup_le (fun k _ => hj.2.2 k)
      have := h1.trans (linf_ball_one_card i)
      exact_mod_cast this
    · have : T.filter (fun j => IsMoore BC.periodic i j) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        rw [Finset.mem_filter] at hj
        exact hex ⟨j, hT j hj.1, Finset.sup_le (fun k _ => hj.2.2 k)⟩
      rw [this]; simp
  calc ∑ i ∈ B, ((T.filter (fun j => IsMoore BC.periodic i j)).card : ℝ)
      ≤ ∑ i ∈ B, (if (∃ j, j ∉ B ∧ linf BC.periodic i j ≤ 1) then (3 : ℝ) ^ D else 0) :=
        Finset.sum_le_sum hi
    _ = (Nbd B 1 : ℝ) * (3 : ℝ) ^ D := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nbd]
    _ ≤ ((D * (2 * 1 * m ^ (D - 1)) : ℕ) : ℝ) * (3 : ℝ) ^ D := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast offCube_bad_card B m c hB 1
    _ = 2 * D * (3 : ℝ) ^ D * (m : ℝ) ^ (D - 1) := by push_cast; ring

lemma coordDist_per_le_open (ℓ : ℕ) (a b : Fin ℓ) :
    coordDist BC.periodic ℓ a b ≤ coordDist BC.open_ ℓ a b := by
  simp only [coordDist]; exact min_le_left _ _

lemma sqSum_open_le (α μ0 : ℝ) (hα : 0 ≤ α) (hμ0 : 1 ≤ μ0) {D L : ℕ} (B T : Finset (Site D L))
    (hT : ∀ j ∈ T, j ∉ B) : sqSum BC.open_ α μ0 B T ≤ sqSum BC.periodic α μ0 B T := by
  unfold sqSum
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum; intro i hi
  apply Finset.sum_le_sum; intro j hj
  have hne : i ≠ j := fun h => hT j hj (h ▸ hi)
  have hdp : (1 : ℝ) ≤ (dist BC.periodic i j : ℝ) := by exact_mod_cast dist_pos BC.periodic i j hne
  have hdo : (dist BC.periodic i j : ℝ) ≤ (dist BC.open_ i j : ℝ) := by
    have : dist BC.periodic i j ≤ dist BC.open_ i j :=
      Finset.sum_le_sum (fun k _ => coordDist_per_le_open L (i k) (j k))
    exact_mod_cast this
  have hr : (dist BC.open_ i j : ℝ) ^ (-(2 * α)) ≤ (dist BC.periodic i j : ℝ) ^ (-(2 * α)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hdo (by linarith)
  have hmu : muW BC.open_ μ0 i j ≤ muW BC.periodic μ0 i j := by
    unfold muW
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      exact ⟨h1.1, fun k => (coordDist_per_le_open L (i k) (j k)).trans (h1.2 k)⟩
    · exact hμ0
    · exact le_rfl
  have hmu0 : 0 ≤ muW BC.open_ μ0 i j := by unfold muW; split_ifs <;> linarith
  have hr0 : 0 ≤ (dist BC.open_ i j : ℝ) ^ (-(2 * α)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : muW BC.open_ μ0 i j ^ 2 ≤ muW BC.periodic μ0 i j ^ 2 := pow_le_pow_left₀ hmu0 hmu 2
  calc muW BC.open_ μ0 i j ^ 2 * (dist BC.open_ i j : ℝ) ^ (-(2 * α))
      ≤ muW BC.periodic μ0 i j ^ 2 * (dist BC.open_ i j : ℝ) ^ (-(2 * α)) :=
        mul_le_mul_of_nonneg_right h2 hr0
    _ ≤ muW BC.periodic μ0 i j ^ 2 * (dist BC.periodic i j : ℝ) ^ (-(2 * α)) :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- site distance vs block distance along one coordinate -/
lemma coord_block (bc : BC) (m Lc : ℕ) (hm : 1 ≤ m) (a b : Fin Lc) (x y : Fin (m * Lc))
    (hx : m * (a : ℕ) ≤ x ∧ (x : ℕ) < m * (a : ℕ) + m)
    (hy : m * (b : ℕ) ≤ y ∧ (y : ℕ) < m * (b : ℕ) + m) :
    m * coordDist bc Lc a b ≤ coordDist bc (m * Lc) x y + (m - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  have hxL := x.isLt
  have hyL := y.isLt
  -- the key linear facts
  have key : ∀ (A B : ℕ), A ≤ B → m * B = m * A + m * (B - A) := by
    intro A B h; rw [← Nat.mul_add]; congr 1; omega
  have hLc : m * Lc = m * (b : ℕ) + m * (Lc - b) := key b Lc hb.le
  have hLc' : m * Lc = m * (a : ℕ) + m * (Lc - a) := key a Lc ha.le
  rcases le_total (a : ℕ) b with hab | hab
  · have e := key a b hab
    have e2 : m * (Lc - ((b : ℕ) - a)) = m * Lc - m * ((b : ℕ) - a) := Nat.mul_sub _ _ _
    cases bc with
    | open_ =>
      simp only [coordDist, Nat.dist]
      have h0 : (a : ℕ) - b = 0 := by omega
      rw [h0, zero_add]
      omega
    | periodic =>
      simp only [coordDist, Nat.dist]
      have h0 : (a : ℕ) - b = 0 := by omega
      simp only [h0, zero_add]
      have hmin : m * min ((b : ℕ) - a) (Lc - ((b : ℕ) - a)) ≤ m * ((b : ℕ) - a) :=
        Nat.mul_le_mul_left _ (min_le_left _ _)
      have hmin2 : m * min ((b : ℕ) - a) (Lc - ((b : ℕ) - a)) ≤ m * (Lc - ((b : ℕ) - a)) :=
        Nat.mul_le_mul_left _ (min_le_right _ _)
      have hle : m * ((b : ℕ) - a) ≤ m * Lc := Nat.mul_le_mul_left _ (by omega)
      rcases le_total ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x))) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
  · have e := key b a hab
    have e2 : m * (Lc - ((a : ℕ) - b)) = m * Lc - m * ((a : ℕ) - b) := Nat.mul_sub _ _ _
    cases bc with
    | open_ =>
      simp only [coordDist, Nat.dist]
      have h0 : (b : ℕ) - a = 0 := by omega
      rw [h0, add_zero]
      omega
    | periodic =>
      simp only [coordDist, Nat.dist]
      have h0 : (b : ℕ) - a = 0 := by omega
      simp only [h0, add_zero]
      have hmin : m * min ((a : ℕ) - b) (Lc - ((a : ℕ) - b)) ≤ m * ((a : ℕ) - b) :=
        Nat.mul_le_mul_left _ (min_le_left _ _)
      have hmin2 : m * min ((a : ℕ) - b) (Lc - ((a : ℕ) - b)) ≤ m * (Lc - ((a : ℕ) - b)) :=
        Nat.mul_le_mul_left _ (min_le_right _ _)
      have hle : m * ((a : ℕ) - b) ≤ m * Lc := Nat.mul_le_mul_left _ (by omega)
      rcases le_total ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x))) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega

lemma B1_bound (bc : BC) {D m Lc : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) (v v' : Site D Lc) (hne : v ≠ v')
    (hnm : ¬ IsMoore bc v v') (α : ℝ) (hα : 0 ≤ α) (μ0 : ℝ) :
    sqSum bc α μ0 (cubeBlock (L := m * Lc) m v) (cubeBlock (L := m * Lc) m v') ≤
      (2 * D : ℝ) ^ α * (m : ℝ) ^ ((D : ℝ) - α) * (dist bc v v' : ℝ) ^ (-α) := by
  have hLc : 1 ≤ Lc := by have := (v ⟨0, by omega⟩).isLt; omega
  have hne' : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k1, _, hk1⟩ := Finset.exists_mem_eq_sup Finset.univ hne'
    (fun k => coordDist bc Lc (v k) (v' k))
  set M := linf bc v v' with hMdef
  have hMk : M = coordDist bc Lc (v k1) (v' k1) := hk1
  have hM2 : 2 ≤ M := by
    by_contra h
    push Not at h
    apply hnm
    refine ⟨hne, fun k => ?_⟩
    have : coordDist bc Lc (v k) (v' k) ≤ M :=
      Finset.le_sup (f := fun k => coordDist bc Lc (v k) (v' k)) (Finset.mem_univ k)
    omega
  set δ := dist bc v v' with hδ
  have hδ1 : 1 ≤ δ := dist_pos bc v v' hne
  have hδM : δ ≤ D * M := dist_le_linf bc v v'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set X : ℝ := (m : ℝ) * δ / (2 * D) with hX
  have hX0 : 0 < X := by
    rw [hX]; have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
    positivity
  -- each pair is far apart and not Moore
  have hpair : ∀ x ∈ cubeBlock (L := m * Lc) m v, ∀ y ∈ cubeBlock (L := m * Lc) m v',
      muW bc μ0 x y ^ 2 * ((dist bc x y : ℝ) ^ (-(2 * α))) ≤ X ^ (-(2 * α)) := by
    intro x hx y hy
    have hxk := (cubeBlock_mem hm v x).mp hx k1
    have hyk := (cubeBlock_mem hm v' y).mp hy k1
    have hcb := coord_block bc m Lc hm (v k1) (v' k1) (x k1) (y k1) hxk hyk
    rw [← hMk] at hcb
    have hcd : coordDist bc (m * Lc) (x k1) (y k1) ≤ dist bc x y := coordDist_le_dist bc x y k1
    have hmM : 2 * m ≤ m * M := by
      have := Nat.mul_le_mul_left m hM2; linarith
    have hnotM : ¬ IsMoore bc x y := by
      intro h
      have := h.2 k1
      omega
    have hmu : muW bc μ0 x y = 1 := by unfold muW; rw [if_neg hnotM]
    rw [hmu, one_pow, one_mul]
    apply Real.rpow_le_rpow_of_nonpos hX0 _ (by linarith)
    -- `X ≤ dist`
    have h1 : (m : ℝ) * M - m + 1 ≤ (dist bc x y : ℝ) := by
      have : m * M ≤ dist bc x y + (m - 1) := by omega
      have h2 : ((m * M : ℕ) : ℝ) ≤ ((dist bc x y + (m - 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hm] at h2
      linarith
    have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hδMR : (δ : ℝ) ≤ D * M := by exact_mod_cast hδM
    rw [hX, div_le_iff₀ (by positivity)]
    have h5 : (m : ℝ) * δ ≤ m * (D * M) := mul_le_mul_of_nonneg_left hδMR hm0.le
    have h3 : (m : ℝ) * M ≤ 2 * ((m : ℝ) * M - m + 1) := by nlinarith
    have h4 : (m : ℝ) * M ≤ 2 * (dist bc x y : ℝ) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 hD0.le
    calc (m : ℝ) * δ ≤ m * (D * M) := h5
      _ = D * (m * M) := by ring
      _ ≤ D * (2 * (dist bc x y : ℝ)) := h6
      _ = (dist bc x y : ℝ) * (2 * D) := by ring
  have hcard : ∀ w : Site D Lc, (cubeBlock (L := m * Lc) m w).card ≤ m ^ D :=
    fun w => offCube_card _ m _ (cubeBlock_offCube hm hLc w)
  unfold sqSum
  calc Real.sqrt (∑ i ∈ cubeBlock (L := m * Lc) m v, ∑ j ∈ cubeBlock (L := m * Lc) m v',
        muW bc μ0 i j ^ 2 * ((dist bc i j : ℝ) ^ (-(2 * α))))
      ≤ Real.sqrt (∑ _i ∈ cubeBlock (L := m * Lc) m v, ∑ _j ∈ cubeBlock (L := m * Lc) m v',
          X ^ (-(2 * α))) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpair i hi j hj))
    _ ≤ Real.sqrt ((m : ℝ) ^ D * (m : ℝ) ^ D * X ^ (-(2 * α))) := by
        apply Real.sqrt_le_sqrt
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((cubeBlock (L := m * Lc) m v).card : ℝ) ≤ (m : ℝ) ^ D := by exact_mod_cast hcard v
        have h2 : ((cubeBlock (L := m * Lc) m v').card : ℝ) ≤ (m : ℝ) ^ D := by exact_mod_cast hcard v'
        have h3 : 0 ≤ X ^ (-(2 * α)) := Real.rpow_nonneg hX0.le _
        have h4 : (0 : ℝ) ≤ ((cubeBlock (L := m * Lc) m v').card : ℝ) := Nat.cast_nonneg _
        calc ((cubeBlock (L := m * Lc) m v).card : ℝ) * (((cubeBlock (L := m * Lc) m v').card : ℝ) * X ^ (-(2 * α)))
            ≤ (m : ℝ) ^ D * ((m : ℝ) ^ D * X ^ (-(2 * α))) := by gcongr
          _ = _ := by ring
    _ = (m : ℝ) ^ D * X ^ (-α) := by
        have e : (m : ℝ) ^ D * (m : ℝ) ^ D * X ^ (-(2 * α)) = ((m : ℝ) ^ D * X ^ (-α)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (X ^ (-α)) 2, ← Real.rpow_mul hX0.le]
          push_cast; ring_nf
        rw [e, Real.sqrt_sq (by positivity)]
    _ = (2 * D : ℝ) ^ α * (m : ℝ) ^ ((D : ℝ) - α) * (δ : ℝ) ^ (-α) := by
        have hδ0 : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
        rw [Real.rpow_neg hX0.le, hX, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hm0.le hδ0.le, Real.rpow_sub hm0, Real.rpow_natCast, Real.rpow_neg hδ0.le]
        have h1 : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm0 _
        have h2 : 0 < (δ : ℝ) ^ α := Real.rpow_pos_of_pos hδ0 _
        have h3 : 0 < (2 * D : ℝ) ^ α := Real.rpow_pos_of_pos (by positivity) _
        field_simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- `K = 2D 3^{D−1}` -/
noncomputable def Kc (D : ℕ) : ℝ := 2 * D * (3 : ℝ) ^ (D - 1)

/-- the constant of Lemma 9 -/
noncomputable def Cl9 (D : ℕ) (α : ℝ) : ℝ :=
  if 2 * α < D then Real.sqrt (Kc D * (2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D))
  else if 2 * α = D then Real.sqrt (Kc D * (2 * D + 1))
  else if 2 * α < D + 1 then CDalpha D α
  else if 2 * α = D + 1 then Real.sqrt (Kc D * (2 * D + 1))
  else Real.sqrt (Kc D * (2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D)))

lemma Kc_nonneg (D : ℕ) : 0 ≤ Kc D := by unfold Kc; positivity

lemma CD_ge (D : ℕ) (hD : 1 ≤ D) : (2 : ℝ) ^ D * 3 ^ D ≤ CD D := by
  unfold CD aD
  have : (0 : ℝ) ≤ 2 ^ D * (D : ℝ) ^ (D - 1) := by positivity
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) D]

lemma Kc_2D_le (D : ℕ) (hD : 1 ≤ D) : Kc D * (2 * D) ≤ CD D ^ 2 := by
  have h1 := CD_ge D hD
  have hD2 : (D : ℝ) ≤ 2 ^ D := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (4 : ℝ) * 3 ^ (D - 1) ≤ 9 ^ D := by
    have e : (9 : ℝ) ^ D = 9 * 9 ^ (D - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e]
    have : (3 : ℝ) ^ (D - 1) ≤ 9 ^ (D - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have : (0 : ℝ) ≤ 9 ^ (D - 1) := by positivity
    linarith
  unfold Kc
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc 2 * (D : ℝ) * 3 ^ (D - 1) * (2 * D) = (D : ℝ) ^ 2 * (4 * 3 ^ (D - 1)) := by ring
    _ ≤ ((2 : ℝ) ^ D) ^ 2 * 9 ^ D := by
        apply mul_le_mul (pow_le_pow_left₀ hD0 hD2 2) h3 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ D * 3 ^ D) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
        ring_nf
    _ ≤ CD D ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

lemma moore_le (D : ℕ) (hD : 1 ≤ D) : 2 * D * (3 : ℝ) ^ D ≤ CD D ^ 2 := by
  have h1 := CD_ge D hD
  have hD2 : (D : ℝ) ≤ 2 ^ D := by exact_mod_cast (Nat.lt_two_pow_self).le
  have : 2 * (D : ℝ) * 3 ^ D ≤ ((2 : ℝ) ^ D * 3 ^ D) ^ 2 := by
    have h4 : (2 : ℝ) ≤ 2 ^ D := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
    have h5 : (1 : ℝ) ≤ 3 ^ D := one_le_pow₀ (by norm_num)
    have h6 : 0 ≤ (3 : ℝ) ^ D := by positivity
    have h7 : 2 * (D : ℝ) ≤ 2 ^ D * 2 ^ D := mul_le_mul h4 hD2 (Nat.cast_nonneg _) (by positivity)
    calc 2 * (D : ℝ) * 3 ^ D ≤ 2 ^ D * 2 ^ D * 3 ^ D := mul_le_mul_of_nonneg_right h7 h6
      _ ≤ 2 ^ D * 2 ^ D * (3 ^ D * 3 ^ D) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      _ = ((2 : ℝ) ^ D * 3 ^ D) ^ 2 := by ring
  exact this.trans (pow_le_pow_left₀ (by positivity) h1 2)

lemma rpow_sq'' (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

lemma natpow_rpow (m : ℕ) (k : ℕ) : (m : ℝ) ^ k = (m : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma log_e_mul (x : ℝ) (hx : 0 < x) : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp]

lemma sqA1 (D : ℕ) (α : ℝ) (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ((m : ℝ) ^ ((D : ℝ) / 2) * (L : ℝ) ^ ((D : ℝ) / 2 - α)) ^ 2 =
      (m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α) := by
  rw [mul_pow, rpow_sq'' _ _ (Nat.cast_nonneg _), rpow_sq'' _ _ (Nat.cast_nonneg _), natpow_rpow]
  congr 2 <;> ring

lemma sqDa (D : ℕ) (α : ℝ) (m : ℕ) :
    ((m : ℝ) ^ ((D : ℝ) - α)) ^ 2 = (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
  rw [rpow_sq'' _ _ (Nat.cast_nonneg _)]; congr 1; ring

lemma sqH (D : ℕ) (m L : ℕ) (hL : 1 ≤ L) :
    ((m : ℝ) ^ ((D : ℝ) / 2) * Real.sqrt (Real.log (Real.exp 1 * L))) ^ 2 =
      (m : ℝ) ^ D * (1 + Real.log L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  rw [mul_pow, rpow_sq'' _ _ (Nat.cast_nonneg _), Real.sq_sqrt (by rw [log_e_mul _ hL0]; linarith),
    log_e_mul _ hL0, natpow_rpow]
  congr 2; ring

lemma sqL (D : ℕ) (hD : 1 ≤ D) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) ^ (((D : ℝ) - 1) / 2) * Real.sqrt (Real.log (Real.exp 1 * m))) ^ 2 =
      (m : ℝ) ^ (D - 1) * (1 + Real.log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  rw [mul_pow, rpow_sq'' _ _ (Nat.cast_nonneg _), Real.sq_sqrt (by rw [log_e_mul _ hm0]; linarith),
    log_e_mul _ hm0, natpow_rpow]
  congr 2; push_cast [Nat.cast_sub hD]; ring

lemma sqE (D : ℕ) (hD : 1 ≤ D) (m : ℕ) :
    ((m : ℝ) ^ (((D : ℝ) - 1) / 2)) ^ 2 = (m : ℝ) ^ (D - 1) := by
  rw [rpow_sq'' _ _ (Nat.cast_nonneg _), natpow_rpow]
  congr 1; push_cast [Nat.cast_sub hD]; ring

lemma mpow_split (D : ℕ) (α : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) = (m : ℝ) ^ D * (m : ℝ) ^ ((D : ℝ) - 2 * α) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [natpow_rpow, ← Real.rpow_add hm0]; congr 1; ring

lemma CDalpha_bound (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (h1 : (D : ℝ) < 2 * α) (h2 : 2 * α < D + 1) :
    Kc D * (2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) ≤ CDalpha D α ^ 2 := by
  have hκ : 0 < 2 * α - D := by linarith
  have hκ' : 0 < (D : ℝ) + 1 - 2 * α := by linarith
  have hDα : 0 < (D : ℝ) - α := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hK := Kc_2D_le D hD
  have hK0 := Kc_nonneg D
  have hCD0 : 0 ≤ CD D := le_trans (by positivity) (CD_ge D hD)
  set Λ := 1 + (D : ℝ) ^ ((D : ℝ) - α) * (1 + 1 / ((D : ℝ) - α)) + 1 / (2 * α - D) +
    1 / ((D : ℝ) + 1 - 2 * α) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ (D : ℝ) ^ ((D : ℝ) - α) * (1 + 1 / ((D : ℝ) - α)) := by positivity
    have : 0 ≤ 1 / (2 * α - D) := by positivity
    have : 0 ≤ 1 / ((D : ℝ) + 1 - 2 * α) := by positivity
    linarith
  have hΛ2 : 1 / (2 * α - D) + 1 / ((D : ℝ) + 1 - 2 * α) ≤ Λ := by
    have : 0 ≤ (D : ℝ) ^ ((D : ℝ) - α) * (1 + 1 / ((D : ℝ) - α)) := by positivity
    linarith
  have hC : CDalpha D α = CD D * Λ := rfl
  rw [hC, mul_pow]
  have hD1 : (1 : ℝ) ≤ 2 * D := by
    have hh : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hinv1 : 0 ≤ 1 / (2 * α - D) := by positivity
  have hinv2 : 0 ≤ 1 / ((D : ℝ) + 1 - 2 * α) := by positivity
  calc Kc D * (2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D))
      ≤ Kc D * (2 * D) * (1 / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) := by
        have : 2 * (D : ℝ) / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D) ≤
            2 * D * (1 / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) := by
          rw [mul_add, ← div_eq_mul_one_div]
          nlinarith
        calc _ ≤ Kc D * (2 * D * (1 / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D))) :=
              mul_le_mul_of_nonneg_left this hK0
          _ = _ := by ring
    _ ≤ CD D ^ 2 * Λ := by
        apply mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ ≤ CD D ^ 2 * Λ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma sq_sqrt_K (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx

lemma regimeA (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα0 : 0 ≤ α) (hαD : α < D) (m L : ℕ) (hm : 1 ≤ m)
    (hmL : m ≤ L) :
    Kc D * Phi D α m L ≤ Cl9 D α ^ 2 * FalphaL D α m L ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hL1 : 1 ≤ L := le_trans hm hmL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hK0 := Kc_nonneg D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  unfold Cl9 FalphaL
  by_cases h1 : 2 * α < D
  · have h1' : α < (D : ℝ) / 2 := by linarith
    rw [if_pos h1, if_pos h1']
    have he : 0 < (D : ℝ) - 2 * α := by linarith
    have hc : 0 ≤ 2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D := by positivity
    rw [Real.sq_sqrt (mul_nonneg hK0 hc), sqA1 D α m L hm hL1]
    have hP := P1 D hD α h1 m L hm
    have hmLr : (m : ℝ) ^ ((D : ℝ) - 2 * α) ≤ (L : ℝ) ^ ((D : ℝ) - 2 * α) :=
      Real.rpow_le_rpow hm0.le (by exact_mod_cast hmL) he.le
    rw [mpow_split D α m hm] at hP
    have hX : 0 ≤ (m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α) := by positivity
    have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
    have hinv : 0 ≤ 1 + 1 / ((D : ℝ) - 2 * α) := by positivity
    have hP' : Phi D α m L ≤ (2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D) *
        ((m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α)) := by
      have h3 : (m : ℝ) ^ D * (m : ℝ) ^ ((D : ℝ) - 2 * α) ≤ (m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α) :=
        mul_le_mul_of_nonneg_left hmLr (by positivity)
      have h4 : (1 + 1 / ((D : ℝ) - 2 * α)) * ((m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α)) ≤
          (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D * ((m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α)) := by
        have := mul_le_mul_of_nonneg_left h2D hinv
        nlinarith
      nlinarith
    calc Kc D * Phi D α m L ≤ Kc D * ((2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D) *
          ((m : ℝ) ^ D * (L : ℝ) ^ ((D : ℝ) - 2 * α))) := mul_le_mul_of_nonneg_left hP' hK0
      _ = _ := by ring
  rw [if_neg h1]
  have h1' : ¬ α < (D : ℝ) / 2 := by intro h; apply h1; linarith
  rw [if_neg h1']
  by_cases h2 : 2 * α = D
  · have h2' : α = (D : ℝ) / 2 := by linarith
    rw [if_pos h2, if_pos h2', Real.sq_sqrt (by positivity), sqH D m L hL1]
    have hP := P2 D hD α h2 m L hm
    have hH : ∑ s ∈ Finset.Ioc m L, (s : ℝ) ^ (-(1 : ℝ)) ≤ 1 + Real.log L :=
      (Ioc_le_Icc m L _ (fun s => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (H3 L)
    have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
    have hmD : 0 ≤ (m : ℝ) ^ D := by positivity
    have hP' : Phi D α m L ≤ (2 * D + 1) * ((m : ℝ) ^ D * (1 + Real.log L)) := by
      have h6 := mul_le_mul_of_nonneg_left hH hmD
      have h5 : (m : ℝ) ^ D ≤ (m : ℝ) ^ D * (1 + Real.log L) := by nlinarith [mul_nonneg hmD hlog]
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * D)
      calc Phi D α m L ≤ 2 * D * (m : ℝ) ^ D + (m : ℝ) ^ D * ∑ s ∈ Finset.Ioc m L, (s : ℝ) ^ (-(1 : ℝ)) := hP
        _ ≤ 2 * D * ((m : ℝ) ^ D * (1 + Real.log L)) + (m : ℝ) ^ D * (1 + Real.log L) := by linarith
        _ = (2 * D + 1) * ((m : ℝ) ^ D * (1 + Real.log L)) := by ring
    calc Kc D * Phi D α m L ≤ Kc D * ((2 * D + 1) * ((m : ℝ) ^ D * (1 + Real.log L))) :=
          mul_le_mul_of_nonneg_left hP' hK0
      _ = _ := by ring
  rw [if_neg h2]
  have h2' : ¬ α = (D : ℝ) / 2 := by intro h; apply h2; linarith
  rw [if_neg h2']
  by_cases h3 : 2 * α < D + 1
  · have h3' : α < ((D : ℝ) + 1) / 2 := by linarith
    rw [if_pos h3, if_pos h3', sqDa]
    have h1'' : (D : ℝ) < 2 * α := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hP := P3 D hD α h1'' h3 m L hm
    have hc := CDalpha_bound D hD α h1'' h3
    calc Kc D * Phi D α m L ≤ Kc D * ((2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) *
          (m : ℝ) ^ (2 * (D : ℝ) - 2 * α)) := mul_le_mul_of_nonneg_left hP hK0
      _ = (Kc D * (2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D))) *
          (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by ring
      _ ≤ CDalpha D α ^ 2 * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  rw [if_neg h3]
  have h3' : ¬ α < ((D : ℝ) + 1) / 2 := by intro h; apply h3; linarith
  rw [if_neg h3']
  by_cases h4 : 2 * α = D + 1
  · have h4' : α = ((D : ℝ) + 1) / 2 := by linarith
    rw [if_pos h4, if_pos h4', Real.sq_sqrt (by positivity), sqL D hD m hm]
    have hP := P4 D hD α h4 m L hm
    calc Kc D * Phi D α m L ≤ Kc D * ((2 * D + 1) * ((m : ℝ) ^ (D - 1) * (1 + Real.log m))) :=
          mul_le_mul_of_nonneg_left hP hK0
      _ = _ := by ring
  · have h4' : ¬ α = ((D : ℝ) + 1) / 2 := by intro h; apply h4; linarith
    rw [if_neg h4, if_neg h4', sqE D hD m]
    have h5 : (D : ℝ) + 1 < 2 * α := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
    have hP := P5 D hD α h5 m L hm
    have hc : 0 ≤ 2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D) := by
      have : 0 < 2 * α - D - 1 := by linarith
      have : 0 < 2 * α - D := by linarith
      positivity
    rw [Real.sq_sqrt (mul_nonneg hK0 hc)]
    calc Kc D * Phi D α m L ≤ Kc D * ((2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D)) *
          (m : ℝ) ^ (D - 1)) := mul_le_mul_of_nonneg_left hP hK0
      _ = _ := by ring

lemma regimeB (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα0 : 0 ≤ α) (hαD : α < D) (m : ℕ) (hm : 1 ≤ m) :
    Kc D * Phi D α m (2 * m) ≤ Cl9 D α ^ 2 * Galpha D α m ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hK0 := Kc_nonneg D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  unfold Cl9 Galpha
  by_cases h1 : 2 * α < D
  · have h1' : 2 * α < (D : ℝ) + 1 := by linarith
    rw [if_pos h1, if_pos h1', sqDa]
    have he : 0 < (D : ℝ) - 2 * α := by linarith
    have hc : 0 ≤ 2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D := by positivity
    rw [Real.sq_sqrt (mul_nonneg hK0 hc)]
    have hP := P1 D hD α h1 m (2 * m) hm
    -- `m^D (2m)^{D-2α} ≤ 2^D m^{2D-2α}`
    have h2m : ((2 * m : ℕ) : ℝ) ^ ((D : ℝ) - 2 * α) ≤ 2 ^ D * (m : ℝ) ^ ((D : ℝ) - 2 * α) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hm0.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hinv : 0 ≤ 1 + 1 / ((D : ℝ) - 2 * α) := by positivity
    have hmD : 0 ≤ (m : ℝ) ^ D := by positivity
    have h3 : (m : ℝ) ^ D * ((2 * m : ℕ) : ℝ) ^ ((D : ℝ) - 2 * α) ≤
        2 ^ D * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
      rw [mpow_split D α m hm]
      calc (m : ℝ) ^ D * ((2 * m : ℕ) : ℝ) ^ ((D : ℝ) - 2 * α)
          ≤ (m : ℝ) ^ D * (2 ^ D * (m : ℝ) ^ ((D : ℝ) - 2 * α)) := mul_le_mul_of_nonneg_left h2m hmD
        _ = _ := by ring
    have hP' : Phi D α m (2 * m) ≤ (2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D) *
        (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by
      have := mul_le_mul_of_nonneg_left h3 hinv
      nlinarith
    calc Kc D * Phi D α m (2 * m) ≤ Kc D * ((2 * D + (1 + 1 / ((D : ℝ) - 2 * α)) * 2 ^ D) *
          (m : ℝ) ^ (2 * (D : ℝ) - 2 * α)) := mul_le_mul_of_nonneg_left hP' hK0
      _ = _ := by ring
  rw [if_neg h1]
  by_cases h2 : 2 * α = D
  · have h2' : 2 * α < (D : ℝ) + 1 := by linarith
    rw [if_pos h2, if_pos h2', sqDa, Real.sq_sqrt (by positivity)]
    have hP := P2 D hD α h2 m (2 * m) hm
    have hH := Ioc_double_le m hm
    have hmD : 0 ≤ (m : ℝ) ^ D := by positivity
    have e : (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) = (m : ℝ) ^ D := by
      rw [natpow_rpow]; congr 1; linarith
    rw [e]
    have hP' : Phi D α m (2 * m) ≤ (2 * D + 1) * (m : ℝ) ^ D := by
      have := mul_le_mul_of_nonneg_left hH hmD
      nlinarith
    calc Kc D * Phi D α m (2 * m) ≤ Kc D * ((2 * D + 1) * (m : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left hP' hK0
      _ = _ := by ring
  rw [if_neg h2]
  by_cases h3 : 2 * α < D + 1
  · rw [if_pos h3, if_pos h3, sqDa]
    have h1'' : (D : ℝ) < 2 * α := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hP := P3 D hD α h1'' h3 m (2 * m) hm
    have hc := CDalpha_bound D hD α h1'' h3
    calc Kc D * Phi D α m (2 * m) ≤ Kc D * ((2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D)) *
          (m : ℝ) ^ (2 * (D : ℝ) - 2 * α)) := mul_le_mul_of_nonneg_left hP hK0
      _ = (Kc D * (2 * D / ((D : ℝ) + 1 - 2 * α) + 1 / (2 * α - D))) *
          (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) := by ring
      _ ≤ CDalpha D α ^ 2 * (m : ℝ) ^ (2 * (D : ℝ) - 2 * α) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  rw [if_neg h3, if_neg h3]
  by_cases h4 : 2 * α = D + 1
  · rw [if_pos h4, if_pos h4, Real.sq_sqrt (by positivity), sqL D hD m hm]
    have hP := P4 D hD α h4 m (2 * m) hm
    calc Kc D * Phi D α m (2 * m) ≤ Kc D * ((2 * D + 1) * ((m : ℝ) ^ (D - 1) * (1 + Real.log m))) :=
          mul_le_mul_of_nonneg_left hP hK0
      _ = _ := by ring
  · rw [if_neg h4, if_neg h4, sqE D hD m]
    have h5 : (D : ℝ) + 1 < 2 * α := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
    have hP := P5 D hD α h5 m (2 * m) hm
    have hc : 0 ≤ 2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D) := by
      have : 0 < 2 * α - D - 1 := by linarith
      have : 0 < 2 * α - D := by linarith
      positivity
    rw [Real.sq_sqrt (mul_nonneg hK0 hc)]
    calc Kc D * Phi D α m (2 * m) ≤ Kc D * ((2 * D * (1 + 1 / (2 * α - D - 1)) + 1 / (2 * α - D)) *
          (m : ℝ) ^ (D - 1)) := mul_le_mul_of_nonneg_left hP hK0
      _ = _ := by ring

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma coord_block_upper (m Lc : ℕ) (hm : 1 ≤ m) (a b : Fin Lc) (x y : Fin (m * Lc))
    (hx : m * (a : ℕ) ≤ x ∧ (x : ℕ) < m * (a : ℕ) + m)
    (hy : m * (b : ℕ) ≤ y ∧ (y : ℕ) < m * (b : ℕ) + m) :
    coordDist BC.periodic (m * Lc) x y ≤ m * coordDist BC.periodic Lc a b + (m - 1) := by
  have ha := a.isLt
  have hb := b.isLt
  have hxL := x.isLt
  have hyL := y.isLt
  have key : ∀ (A B : ℕ), A ≤ B → m * B = m * A + m * (B - A) := by
    intro A B h; rw [← Nat.mul_add]; congr 1; omega
  rcases le_total (a : ℕ) b with hab | hab
  · have e := key a b hab
    have e2 : m * (Lc - ((b : ℕ) - a)) = m * Lc - m * ((b : ℕ) - a) := Nat.mul_sub _ _ _
    have hle : m * ((b : ℕ) - a) ≤ m * Lc := Nat.mul_le_mul_left _ (by omega)
    simp only [coordDist, Nat.dist]
    have h0 : (a : ℕ) - b = 0 := by omega
    simp only [h0, zero_add]
    rcases le_total ((b : ℕ) - a) (Lc - ((b : ℕ) - a)) with h | h
    · rw [min_eq_left h]
      have := min_le_left ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x)))
      omega
    · rw [min_eq_right h, e2]
      have := min_le_right ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x)))
      omega
  · have e := key b a hab
    have e2 : m * (Lc - ((a : ℕ) - b)) = m * Lc - m * ((a : ℕ) - b) := Nat.mul_sub _ _ _
    have hle : m * ((a : ℕ) - b) ≤ m * Lc := Nat.mul_le_mul_left _ (by omega)
    simp only [coordDist, Nat.dist]
    have h0 : (b : ℕ) - a = 0 := by omega
    simp only [h0, add_zero]
    rcases le_total ((a : ℕ) - b) (Lc - ((a : ℕ) - b)) with h | h
    · rw [min_eq_left h]
      have := min_le_left ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x)))
      omega
    · rw [min_eq_right h, e2]
      have := min_le_right ((x : ℕ) - y + (y - x)) (m * Lc - ((x : ℕ) - y + (y - x)))
      omega

lemma moore_term (D : ℕ) (hD : 1 ≤ D) (m : ℕ) (μ0 : ℝ) (hμ0 : 1 ≤ μ0) (X : ℝ) (hX0 : 0 ≤ X)
    (hX : X ≤ 2 * D * (3 : ℝ) ^ D * (m : ℝ) ^ (D - 1)) :
    (μ0 - 1) * Real.sqrt X ≤ CD D * (μ0 - 1) * (m : ℝ) ^ (((D : ℝ) - 1) / 2) := by
  have hCD0 : 0 ≤ CD D := le_trans (by positivity) (CD_ge D hD)
  have h1 : Real.sqrt (2 * D * (3 : ℝ) ^ D) ≤ CD D := by
    rw [Real.sqrt_le_left hCD0]
    exact moore_le D hD
  have h2 : Real.sqrt ((m : ℝ) ^ (D - 1)) = (m : ℝ) ^ (((D : ℝ) - 1) / 2) := by
    rw [← sqE D hD m, Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have h3 : Real.sqrt X ≤ CD D * (m : ℝ) ^ (((D : ℝ) - 1) / 2) := by
    calc Real.sqrt X ≤ Real.sqrt (2 * D * (3 : ℝ) ^ D * (m : ℝ) ^ (D - 1)) := Real.sqrt_le_sqrt hX
      _ = Real.sqrt (2 * D * (3 : ℝ) ^ D) * Real.sqrt ((m : ℝ) ^ (D - 1)) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ CD D * (m : ℝ) ^ (((D : ℝ) - 1) / 2) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ μ0 - 1)
  linarith

lemma Cl9_nonneg (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hαD : α < D) : 0 ≤ Cl9 D α := by
  unfold Cl9
  split_ifs with h1 h2 h3 h4
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · have hCD0 : 0 ≤ CD D := le_trans (by positivity) (CD_ge D hD)
    have hk : 0 < 2 * α - D := by
      rcases lt_or_eq_of_le (not_lt.mp h1) with h | h
      · linarith
      · exact absurd h.symm h2
    have hk' : 0 < (D : ℝ) + 1 - 2 * α := by linarith
    have hDα : 0 < (D : ℝ) - α := by linarith
    unfold CDalpha
    positivity
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

lemma FalphaL_nonneg (D : ℕ) (α : ℝ) (m L : ℕ) : 0 ≤ FalphaL D α m L := by
  unfold FalphaL
  split_ifs <;> positivity

lemma Galpha_nonneg (D : ℕ) (α : ℝ) (m : ℕ) : 0 ≤ Galpha D α m := by
  unfold Galpha
  split_ifs <;> positivity

lemma sqrt_bound (A K C F : ℝ) (hA : A ≤ K) (hK : K ≤ C ^ 2 * F ^ 2) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    Real.sqrt A ≤ C * F := by
  calc Real.sqrt A ≤ Real.sqrt (C ^ 2 * F ^ 2) := Real.sqrt_le_sqrt (hA.trans hK)
    _ = C * F := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC hF)]

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

/-- **Lemma 9** (geometric square sums for a cube and for blocks of an exact partition). -/
theorem solution (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    ∃ C : ℝ, (D / 2 < α → α < (D + 1) / 2 → C = CollectivityEntanglement.CDalpha D α) ∧
    ∀ (bc : CollectivityEntanglement.BC) (μ0 : ℝ), 1 ≤ μ0 →
      (∀ (L m : ℕ) (B : Finset (CollectivityEntanglement.Site D L)), 1 ≤ m → m ≤ L →
        CollectivityEntanglement.IsCube bc B m →
        CollectivityEntanglement.sqSum bc α μ0 B Bᶜ ≤
          C * CollectivityEntanglement.FalphaL D α m L +
            CollectivityEntanglement.CD D * (μ0 - 1) * (m : ℝ) ^ (((D : ℝ) - 1) / 2)) ∧
      (∀ (m Lc : ℕ) (v v' : CollectivityEntanglement.Site D Lc), 1 ≤ m → v ≠ v' →
        (¬ CollectivityEntanglement.IsMoore bc v v' →
          CollectivityEntanglement.sqSum bc α μ0 (CollectivityEntanglement.cubeBlock (L := m * Lc) m v)
            (CollectivityEntanglement.cubeBlock (L := m * Lc) m v') ≤
            (2 * D : ℝ) ^ α * (m : ℝ) ^ ((D : ℝ) - α) *
              (CollectivityEntanglement.dist bc v v' : ℝ) ^ (-α)) ∧
        (CollectivityEntanglement.IsMoore bc v v' →
          CollectivityEntanglement.sqSum bc α μ0 (CollectivityEntanglement.cubeBlock (L := m * Lc) m v)
            (CollectivityEntanglement.cubeBlock (L := m * Lc) m v') ≤
            C * CollectivityEntanglement.Galpha D α m +
              CollectivityEntanglement.CD D * (μ0 - 1) * (m : ℝ) ^ (((D : ℝ) - 1) / 2))) := by
  open CollectivityEntanglement in
  refine ⟨Cl9 D α, ?_, ?_⟩
  · intro h1 h2
    unfold Cl9
    rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
  · intro bc μ0 hμ0
    have hC0 := Cl9_nonneg D hD α hαD
    have hK : ∀ m S : ℕ, 2 * D * (3 : ℝ) ^ (D - 1) * Phi D α m S = Kc D * Phi D α m S :=
      fun m S => rfl
    constructor
    · intro L m B hm hmL hcube
      have hT : ∀ j ∈ Bᶜ, j ∉ B := fun j hj => Finset.mem_compl.mp hj
      obtain ⟨c, hoff⟩ := isCube_offCube bc B m hmL hm hcube
      have hper : sqSum bc α μ0 B Bᶜ ≤ sqSum BC.periodic α μ0 B Bᶜ := by
        cases bc
        · exact sqSum_open_le α μ0 hα0 hμ0 B Bᶜ hT
        · exact le_rfl
      refine hper.trans ((sqSum_split BC.periodic α μ0 hα0 hμ0 B Bᶜ hT).trans ?_)
      apply add_le_add
      · have hS : ∀ i ∈ B, ∀ j ∈ Bᶜ, linf BC.periodic i j ≤ L :=
          fun i _ j _ => (linf_lt BC.periodic (by omega) i j).le
        have h1 := pair_sum_Phi hD B Bᶜ m c hoff hm hT L hS α hα0
        rw [hK] at h1
        exact sqrt_bound _ _ _ _ h1 (regimeA D hD α hα0 hαD m L hm hmL) hC0 (FalphaL_nonneg D α m L)
      · have hmc := mooreCount_le B Bᶜ m c hoff hT
        have hmc0 : 0 ≤ mooreCount BC.periodic B Bᶜ := by
          unfold mooreCount; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        exact moore_term D hD m μ0 hμ0 _ hmc0 hmc
    · intro m Lc v v' hm hne
      constructor
      · intro hnm
        exact B1_bound bc hD hm v v' hne hnm α hα0 μ0
      · intro hM
        have hLc : 1 ≤ Lc := by have := (v ⟨0, by omega⟩).isLt; omega
        set Bv := cubeBlock (L := m * Lc) m v with hBv
        set Bv' := cubeBlock (L := m * Lc) m v' with hBv'
        have hT : ∀ j ∈ Bv', j ∉ Bv := by
          intro j hj hj'
          apply hne
          funext k
          have h1 := (cubeBlock_mem hm v j).mp hj' k
          have h2 := (cubeBlock_mem hm v' j).mp hj k
          apply Fin.ext
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hlt
          · have : m * ((v k : ℕ) + 1) ≤ m * (v' k : ℕ) := Nat.mul_le_mul_left _ hlt
            rw [Nat.mul_succ] at this
            omega
          · have : m * ((v' k : ℕ) + 1) ≤ m * (v k : ℕ) := Nat.mul_le_mul_left _ hlt
            rw [Nat.mul_succ] at this
            omega
        have hper : sqSum bc α μ0 Bv Bv' ≤ sqSum BC.periodic α μ0 Bv Bv' := by
          cases bc
          · exact sqSum_open_le α μ0 hα0 hμ0 Bv Bv' hT
          · exact le_rfl
        have hoff := cubeBlock_offCube hm hLc v
        refine hper.trans ((sqSum_split BC.periodic α μ0 hα0 hμ0 Bv Bv' hT).trans ?_)
        apply add_le_add
        · have hMk : ∀ k, coordDist BC.periodic Lc (v k) (v' k) ≤ 1 := by
            intro k
            cases bc
            · exact (coordDist_per_le_open Lc (v k) (v' k)).trans (hM.2 k)
            · exact hM.2 k
          have hS : ∀ i ∈ Bv, ∀ j ∈ Bv', linf BC.periodic i j ≤ 2 * m := by
            intro i hi j hj
            apply Finset.sup_le
            intro k _
            have h1 := coord_block_upper m Lc hm (v k) (v' k) (i k) (j k)
              ((cubeBlock_mem hm v i).mp hi k) ((cubeBlock_mem hm v' j).mp hj k)
            have h2 := Nat.mul_le_mul_left m (hMk k)
            omega
          have h1 := pair_sum_Phi hD Bv Bv' m _ hoff hm hT (2 * m) hS α hα0
          rw [hK] at h1
          exact sqrt_bound _ _ _ _ h1 (regimeB D hD α hα0 hαD m hm) hC0 (Galpha_nonneg D α m)
        · have hmc := mooreCount_le Bv Bv' m _ hoff hT
          have hmc0 : 0 ≤ mooreCount BC.periodic Bv Bv' := by
            unfold mooreCount; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          exact moore_term D hD m μ0 hμ0 _ hmc0 hmc
