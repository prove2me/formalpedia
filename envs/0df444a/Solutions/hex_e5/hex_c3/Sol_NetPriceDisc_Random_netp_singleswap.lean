-- Prove2me | solution 1 for NetPriceDisc.Random.netp_singleswap
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T20:02:10.610585+00:00
-- url     : https://prove2.me/submissions/10ff81fe-fb8e-4a06-b966-ba2aa75d9c4b

import Mathlib
set_option autoImplicit false
namespace NetPriceDisc.Random

lemma struct_of_card {n k : ℕ} (v : Fin (k+1) → Fin n) (h : (Finset.univ.image v).card = k) :
    ∃ a b : Fin (k+1), a ≠ b ∧ ∀ x y, v x = v y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hni : ¬ Function.Injective v := by
    intro hi
    have := Finset.card_image_of_injective Finset.univ hi
    simp at this; omega
  rw [Function.Injective] at hni
  push_neg at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  refine ⟨a, b, hne, ?_⟩
  have himg : Finset.univ.image (fun z : Fin k => v (b.succAbove z)) = Finset.univ.image v := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      by_cases hx : x = b
      · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := a) (y := b) hne
        exact ⟨z, by rw [hz, hx]; exact hab⟩
      · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := x) (y := b) hx
        exact ⟨z, by rw [hz]⟩
  have hinj : Function.Injective (fun z : Fin k => v (b.succAbove z)) := by
    have h2 : (Finset.univ.image (fun z : Fin k => v (b.succAbove z))).card
        = (Finset.univ : Finset (Fin k)).card := by rw [himg, h]; simp
    have := Finset.card_image_iff.mp h2
    intro x y hxy; exact this (by simp) (by simp) hxy
  have key : ∀ x, x ≠ b → ∃ z, b.succAbove z = x := fun x hx =>
    Fin.exists_succAbove_eq (x := x) (y := b) hx
  intro x y hxy
  by_cases hx : x = b <;> by_cases hy : y = b
  · left; rw [hx, hy]
  · obtain ⟨z2, hz2⟩ := key y hy
    obtain ⟨z1, hz1⟩ := key a hne
    have : z1 = z2 := hinj (by
      show v (b.succAbove z1) = v (b.succAbove z2)
      rw [hz1, hz2, ← hxy, hx]; exact hab)
    right; right; refine ⟨hx, ?_⟩; rw [← hz2, ← this, hz1]
  · obtain ⟨z2, hz2⟩ := key x hx
    obtain ⟨z1, hz1⟩ := key a hne
    have : z1 = z2 := hinj (by
      show v (b.succAbove z1) = v (b.succAbove z2)
      rw [hz1, hz2, hxy, hy]; exact hab)
    right; left; refine ⟨?_, hy⟩; rw [← hz2, ← this, hz1]
  · obtain ⟨z2, hz2⟩ := key y hy
    obtain ⟨z1, hz1⟩ := key x hx
    have : z1 = z2 := hinj (by
      show v (b.succAbove z1) = v (b.succAbove z2)
      rw [hz1, hz2]; exact hxy)
    left; rw [← hz1, ← hz2, this]


lemma coin {n k : ℕ} (v : Fin (k+1) → Fin n) (w : Fin k → Bool) (a b : Fin (k+1))
    (hP : ∀ x y, v x = v y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (x y : Fin k) (hxy : x.val < y.val)
    (h : (if w x then (v x.succ, v x.castSucc) else (v x.castSucc, v x.succ))
        = (if w y then (v y.succ, v y.castSucc) else (v y.castSucc, v y.succ))) :
    y.val = x.val + 1 ∧ w x ≠ w y ∧ v x.castSucc = v y.succ := by
  have hP' : ∀ x y, v x = v y → x.val = y.val ∨ (x.val = a.val ∧ y.val = b.val) ∨
      (x.val = b.val ∧ y.val = a.val) := by
    intro x y hv
    rcases hP x y hv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h]
    · right; left; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · right; right; rw [h1, h2]; exact ⟨rfl, rfl⟩
  have hab : a ≠ b ∨ True := Or.inr trivial
  cases hx : w x <;> cases hy : w y <;> simp only [hx, hy, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq] at h
  · obtain ⟨h1, h2⟩ := h
    have e1 := hP' _ _ h1
    have e2 := hP' _ _ h2
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    omega
  · obtain ⟨h1, h2⟩ := h
    have e1 := hP' _ _ h1
    have e2 := hP' _ _ h2
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    refine ⟨by omega, by simp, h1⟩
  · obtain ⟨h1, h2⟩ := h
    have e1 := hP' _ _ h1
    have e2 := hP' _ _ h2
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    refine ⟨by omega, by simp, ?_⟩
    exact h2
  · obtain ⟨h1, h2⟩ := h
    have e1 := hP' _ _ h1
    have e2 := hP' _ _ h2
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    omega


lemma count_skip {n k : ℕ} (p i : Fin (k+1)) (hip : i ≠ p) :
    (Finset.univ.filter (fun v : Fin (k+1) → Fin n =>
      v i = v p ∧ Function.Injective (fun z : Fin k => v (p.succAbove z)))).card ≤ n.descFactorial k := by
  have hT : (Finset.univ.filter (fun u : Fin k → Fin n => Function.Injective u)).card
      = n.descFactorial k := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)),
      Fintype.card_embedding_eq]
    simp
  rw [← hT]
  apply Finset.card_le_card_of_injOn (fun v => fun z : Fin k => v (p.succAbove z))
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
    exact hv.2
  · intro v1 hv1 v2 hv2 h12
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv1 hv2
    funext z
    by_cases hz : z = p
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := i) (y := p) hip
      have e1 : v1 z = v1 (p.succAbove j) := by rw [hj, hz]; exact hv1.1.symm
      have e2 : v2 z = v2 (p.succAbove j) := by rw [hj, hz]; exact hv2.1.symm
      rw [e1, e2]; exact congrFun h12 j
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := z) (y := p) hz
      rw [← hj]; exact congrFun h12 j


/-- term used in the final bound -/
noncomputable def Gt {n k : ℕ} (q : ℝ) (w : Fin k → Bool) (s : Fin k) (v : Fin (k+1) → Fin n) : ℝ :=
  if h : s.val + 1 < k then
    (if w s = w ⟨s.val + 1, h⟩ then 0 else
      if (v s.castSucc = v (⟨s.val + 1, h⟩ : Fin k).succ ∧
          Function.Injective (fun z : Fin k => v ((⟨s.val + 1, h⟩ : Fin k).succ.succAbove z)))
      then q ^ (k - 1) else 0)
  else 0

lemma Gt_nonneg {n k : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (w : Fin k → Bool) (s : Fin k)
    (v : Fin (k+1) → Fin n) : 0 ≤ Gt q w s v := by
  unfold Gt
  split_ifs <;> first | exact le_refl _ | positivity

lemma pointwise {n k : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool)
    (v : Fin (k+1) → Fin n)
    (hc : ∀ t : Fin k, v t.castSucc ≠ v t.succ) (hcard : (Finset.univ.image v).card = k)
    (hD : (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card < k) :
    q ^ (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card
      ≤ ∑ s : Fin k, Gt q w s v := by
  obtain ⟨a, b, hab, hP⟩ := struct_of_card v hcard
  set A : Fin k → Fin n × Fin n := fun t =>
    if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ) with hA
  have hni : ¬ Function.Injective A := by
    intro hi
    have := Finset.card_image_of_injective Finset.univ hi
    simp at this; omega
  rw [Function.Injective] at hni
  push_neg at hni
  obtain ⟨x0, y0, hxy0, hne0⟩ := hni
  have hsym : ∃ x y : Fin k, x.val < y.val ∧ A x = A y := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne0) with hlt | hgt
    · exact ⟨x0, y0, hlt, hxy0⟩
    · exact ⟨y0, x0, hgt, hxy0.symm⟩
  obtain ⟨x, y, hxy, hAxy⟩ := hsym
  obtain ⟨hy1, hw, hv⟩ := coin v w a b hP x y hxy hAxy
  have hP' : ∀ x y, v x = v y → x.val = y.val ∨ (x.val = a.val ∧ y.val = b.val) ∨
      (x.val = b.val ∧ y.val = a.val) := by
    intro x y hv
    rcases hP x y hv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h]
    · right; left; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · right; right; rw [h1, h2]; exact ⟨rfl, rfl⟩
  have hxe := hP' _ _ hv
  simp only [Fin.val_castSucc, Fin.val_succ] at hxe
  -- D >= k-1
  have hinjA : Set.InjOn A ((Finset.univ.erase y : Finset (Fin k)) : Set (Fin k)) := by
    intro u hu u' hu' huu
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hu hu'
    by_contra hne
    have key : ∀ u u' : Fin k, u ≠ y → u' ≠ y → u.val < u'.val → A u = A u' → False := by
      intro u u' hu hu' hlt h
      obtain ⟨h1, h2, h3⟩ := coin v w a b hP u u' hlt h
      have e := hP' _ _ h3
      simp only [Fin.val_castSucc, Fin.val_succ] at e
      have : u.val ≠ y.val := fun h => hu (Fin.ext h)
      have : u'.val ≠ y.val := fun h => hu' (Fin.ext h)
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact key u u' hu hu' hlt huu
    · exact key u' u hu' hu hgt huu.symm
  have hDge : k - 1 ≤ (Finset.univ.image A).card := by
    have h1 := Finset.card_image_of_injOn hinjA
    have h2 : (Finset.univ.erase y).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have h3 : (Finset.image A (Finset.univ.erase y)).card ≤ (Finset.univ.image A).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
    omega
  have hq : q ^ (Finset.univ.image A).card ≤ q ^ (k - 1) := pow_le_pow_of_le_one hq0 hq1 hDge
  -- the term Gt x v
  have hxk : x.val + 1 < k := by omega
  have hyx : y = ⟨x.val + 1, hxk⟩ := Fin.ext hy1
  have hGx : Gt q w x v = q ^ (k - 1) := by
    unfold Gt
    rw [dif_pos hxk]
    have hwx : w x ≠ w ⟨x.val + 1, hxk⟩ := by rw [← hyx]; exact hw
    rw [if_neg hwx]
    rw [if_pos]
    rw [← hyx]
    refine ⟨hv, ?_⟩
    have hmem : y.succ = a ∨ y.succ = b := by
      rcases hP _ _ hv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have := congrArg Fin.val h; simp at this; omega
      · right; exact h2
      · left; exact h2
    intro z1 z2 h12
    rcases hP _ _ h12 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.succAbove_right_injective h
    · exfalso
      rcases hmem with hm | hm
      · exact Fin.succAbove_ne y.succ z1 (by rw [h1, ← hm])
      · exact Fin.succAbove_ne y.succ z2 (by rw [h2, ← hm])
    · exfalso
      rcases hmem with hm | hm
      · exact Fin.succAbove_ne y.succ z2 (by rw [h2, ← hm])
      · exact Fin.succAbove_ne y.succ z1 (by rw [h1, ← hm])
  calc q ^ (Finset.univ.image A).card ≤ q ^ (k - 1) := hq
    _ = Gt q w x v := hGx.symm
    _ ≤ ∑ s : Fin k, Gt q w s v :=
        Finset.single_le_sum (f := fun s => Gt q w s v) (fun s _ => Gt_nonneg q hq0 w s v)
          (Finset.mem_univ x)


lemma sum_Gt {n k : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (w : Fin k → Bool) (s : Fin k) :
    ∑ v : Fin (k+1) → Fin n, Gt q w s v ≤
      (if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1) else 0)
        * (n.descFactorial k : ℝ) * q ^ (k - 1) := by
  unfold Gt
  by_cases h : s.val + 1 < k
  · simp only [dif_pos h]
    by_cases hw : w s = w ⟨s.val + 1, h⟩
    · simp [hw]
    · simp only [if_neg hw]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_mul]
      have := count_skip (n := n) (k := k) (⟨s.val + 1, h⟩ : Fin k).succ s.castSucc
        (by intro h2; have := congrArg Fin.val h2; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega)
      have h3 : ((Finset.univ.filter (fun v : Fin (k+1) → Fin n =>
          v s.castSucc = v (⟨s.val + 1, h⟩ : Fin k).succ ∧
          Function.Injective (fun z : Fin k => v ((⟨s.val + 1, h⟩ : Fin k).succ.succAbove z)))).card : ℝ)
          ≤ n.descFactorial k := by exact_mod_cast this
      have hq : 0 ≤ q ^ (k - 1) := pow_nonneg hq0 _
      nlinarith
  · simp [dif_neg h]

theorem main (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card = k ∧
          (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card < k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ (∑ s : Fin k, if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1)
        else 0) * (n.descFactorial k : ℝ) * q ^ (k - 1) := by
  calc _ ≤ ∑ v : Fin (k + 1) → Fin n, ∑ s : Fin k, Gt q w s v := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with h
        · exact pointwise q hq0 hq1 w v h.1 h.2.1 h.2.2
        · exact Finset.sum_nonneg (fun s _ => Gt_nonneg q hq0 w s v)
    _ = ∑ s : Fin k, ∑ v : Fin (k + 1) → Fin n, Gt q w s v := Finset.sum_comm
    _ ≤ ∑ s : Fin k, (if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1)
        else 0) * (n.descFactorial k : ℝ) * q ^ (k - 1) :=
        Finset.sum_le_sum (fun s _ => sum_Gt q hq0 w s)
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

end NetPriceDisc.Random

theorem solution (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card = k ∧
          (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card < k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ (∑ s : Fin k, if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1)
        else 0) * (n.descFactorial k : ℝ) * q ^ (k - 1) :=
  NetPriceDisc.Random.main n k q hq0 hq1 w
