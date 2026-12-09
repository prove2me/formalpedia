-- Prove2me | solution 1 for Cycbp.cycle_path_ends
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:32.667639+00:00
-- url     : https://prove2.me/submissions/758bb24c-0a1b-475c-aef4-711bcefe24cc

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq

open SimpleGraph Cycbp

variable {k : ℕ}

/-- The vertex `v : Fin k` read in `ZMod k`. -/
def cycPhi (v : Fin k) : ZMod k := (v.val : ZMod k)

theorem cycPhi_injective : Function.Injective (cycPhi (k := k)) := by
  intro u v h
  apply Fin.ext
  have hm : u.val ≡ v.val [MOD k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  simp only [Nat.ModEq, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at hm
  exact hm

theorem one_ne_zero_zmod (hk : 1 < k) : (1 : ZMod k) ≠ 0 := by
  intro hc
  have h1 : ((1 : ℕ) : ZMod k) = ((0 : ℕ) : ZMod k) := by simpa using hc
  rw [ZMod.natCast_eq_natCast_iff] at h1
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.zero_mod] at h1
  omega

theorem one_ne_neg_one_zmod (hk : 2 < k) : (1 : ZMod k) ≠ -1 := by
  intro hc
  have h2 : (2 : ZMod k) = 0 := by
    have h := congrArg (· + 1) hc
    simp only [neg_add_cancel, add_zero] at h
    calc (2 : ZMod k) = 1 + 1 := by norm_num
      _ = 0 := h
  have h2' : ((2 : ℕ) : ZMod k) = ((0 : ℕ) : ZMod k) := by
    simpa using h2
  rw [ZMod.natCast_eq_natCast_iff] at h2'
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.zero_mod] at h2'
  omega

theorem cycPhi_add_one_of_emod {u v : Fin k}
    (h : ((v.val : ℤ) - u.val) % (k : ℤ) = 1) : cycPhi v = cycPhi u + 1 := by
  have hcast : (((v.val : ℤ) - u.val : ℤ) : ZMod k) = 1 := by
    rw [← ZMod.intCast_mod, h]
    norm_num
  push_cast at hcast
  have h2 := sub_eq_iff_eq_add.mp hcast
  rwa [add_comm] at h2

theorem emod_one_of_cycPhi_add_one (hk3 : 3 ≤ k) {u v : Fin k}
    (h : cycPhi v = cycPhi u + 1) : ((v.val : ℤ) - u.val) % (k : ℤ) = 1 := by
  have h' : ((v.val : ℕ) : ZMod k) = (((u.val + 1 : ℕ)) : ZMod k) := by
    push_cast
    exact h
  have hm : v.val ≡ u.val + 1 [MOD k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
  have hmi : (v.val : ℤ) ≡ (u.val : ℤ) + 1 [ZMOD (k : ℤ)] := by
    have := (Int.natCast_modEq_iff).mpr hm
    push_cast at this ⊢
    exact this
  have hsub := hmi.sub (Int.ModEq.refl (u.val : ℤ))
  simp only [add_sub_cancel_left] at hsub
  have h1 : (1 : ℤ) % (k : ℤ) = 1 :=
    Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1 < k by omega))
  have heq : ((v.val : ℤ) - u.val) % (k : ℤ) = (1 : ℤ) % (k : ℤ) := hsub
  rwa [h1] at heq

theorem adj_iff_cycPhi (hk3 : 3 ≤ k) (u v : Fin k) :
    (Jg k 1).Adj u v ↔ cycPhi v = cycPhi u + 1 ∨ cycPhi v = cycPhi u - 1 := by
  constructor
  · intro h
    obtain ⟨-, hdisj⟩ := h
    rcases hdisj with h | h | h | h
    · exact Or.inl (cycPhi_add_one_of_emod h)
    · have hswap : cycPhi u = cycPhi v + 1 := cycPhi_add_one_of_emod h
      exact Or.inr (eq_sub_of_add_eq hswap.symm)
    · obtain ⟨hu, hv⟩ := h
      refine Or.inl ?_
      simp [cycPhi, hu, hv]
    · obtain ⟨hu, hv⟩ := h
      refine Or.inr ?_
      simp [cycPhi, hu, hv]
  · rintro (h | h)
    · have hne : u ≠ v := by
        intro heq
        have h' := h
        rw [heq] at h'
        have h10 := one_ne_zero_zmod (k := k) (by omega)
        apply h10
        have : cycPhi v + 0 = cycPhi v + 1 := by rw [add_zero]; exact h'
        exact (add_left_cancel_iff.mp this).symm
      exact ⟨hne, Or.inl (emod_one_of_cycPhi_add_one hk3 h)⟩
    · have hswap : cycPhi u = cycPhi v + 1 := eq_add_of_sub_eq h.symm
      have hne : u ≠ v := by
        intro heq
        have h' := hswap
        rw [heq] at h'
        have h10 := one_ne_zero_zmod (k := k) (by omega)
        apply h10
        have : cycPhi v + 0 = cycPhi v + 1 := by rw [add_zero]; exact h'
        exact (add_left_cancel_iff.mp this).symm
      exact ⟨hne, Or.inr (Or.inl (emod_one_of_cycPhi_add_one hk3 hswap))⟩

theorem solution (hk3 : 3 ≤ k) {f : ℕ → Fin k} {a b : Fin k}
    (hf : IsPathFn (Jg k 1) k f a b) : (Jg k 1).Adj a b := by
  have hkpos : 0 < k := by omega
  have h10 : (1 : ZMod k) ≠ 0 := one_ne_zero_zmod (by omega)
  have hpm : (1 : ZMod k) ≠ -1 := one_ne_neg_one_zmod (by omega)
  have hpm' : cycPhi a + 1 ≠ cycPhi a - 1 := by
    intro hc
    apply hpm
    have hcc : cycPhi a + 1 = cycPhi a + -1 := by rw [sub_eq_add_neg] at hc; exact hc
    exact add_left_cancel_iff.mp hcc
  -- `f` restricted to `Fin k` is a bijection onto `Fin k`.
  have hg_inj : Function.Injective (fun i : Fin k => f i.val) := by
    intro i j hij
    apply Fin.ext
    exact hf.inj i.val j.val i.isLt j.isLt hij
  have hg_surj := Finite.surjective_of_injective hg_inj
  -- The first step from `a` is one of its two cycle neighbours.
  have hadj1 : (Jg k 1).Adj a (f 1) := by
    have h := hf.adj 0 (by omega)
    simp only [zero_add, hf.start] at h
    exact h
  have hf1 : cycPhi (f 1) = cycPhi a + 1 ∨ cycPhi (f 1) = cycPhi a - 1 :=
    (adj_iff_cycPhi hk3 a (f 1)).mp hadj1
  -- Pick `a'`, the other cycle neighbour of `a`.
  have hcast_km1 : ((k - 1 : ℕ) : ZMod k) = -1 := by
    have hkk : ((k : ℕ) : ZMod k) = 0 := ZMod.natCast_self k
    have hsum : ((k - 1 : ℕ) : ZMod k) + 1 = 0 := by
      have e : ((k - 1 : ℕ) : ZMod k) + 1 = ((k : ℕ) : ZMod k) := by
        have hstep : ((k - 1 : ℕ) : ZMod k) + 1 = (((k - 1 + 1 : ℕ)) : ZMod k) := by
          push_cast
          ring
        rw [hstep, show k - 1 + 1 = k by omega]
      rw [e, hkk]
    exact eq_neg_of_add_eq_zero_left hsum
  obtain ⟨a', ha'phi, ha'ne_f1, ha'ne_a, ha_rel⟩ :
      ∃ a' : Fin k, (cycPhi a' = cycPhi a + 1 ∨ cycPhi a' = cycPhi a - 1) ∧
        a' ≠ f 1 ∧ a' ≠ a ∧ (cycPhi a = cycPhi a' + 1 ∨ cycPhi a = cycPhi a' - 1) := by
    rcases hf1 with h | h
    · refine ⟨⟨(a.val + (k - 1)) % k, Nat.mod_lt _ hkpos⟩, Or.inr ?_, ?_, ?_, Or.inl ?_⟩
      · have hphi : cycPhi ⟨(a.val + (k - 1)) % k, Nat.mod_lt _ hkpos⟩ = cycPhi a - 1 := by
          simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, hcast_km1, sub_eq_add_neg]
        exact hphi
      · intro heq
        apply hpm
        have hphi := congrArg cycPhi heq
        rw [h] at hphi
        simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, hcast_km1, sub_eq_add_neg] at hphi
        exact (add_left_cancel_iff.mp hphi).symm
      · intro heq
        apply h10
        have hphi := congrArg cycPhi heq
        simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, hcast_km1, sub_eq_add_neg] at hphi
        have : cycPhi a + -1 = cycPhi a + 0 := by rw [add_zero]; exact hphi
        have hneg : (-1 : ZMod k) = 0 := add_left_cancel_iff.mp this
        rw [neg_eq_zero] at hneg
        exact hneg
      · simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, hcast_km1, sub_eq_add_neg]
        simp only [add_assoc, neg_add_cancel, add_zero]
    · refine ⟨⟨(a.val + 1) % k, Nat.mod_lt _ hkpos⟩, Or.inl ?_, ?_, ?_, Or.inr ?_⟩
      · simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      · intro heq
        apply hpm
        have hphi := congrArg cycPhi heq
        rw [h] at hphi
        simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, sub_eq_add_neg] at hphi
        exact add_left_cancel_iff.mp hphi
      · intro heq
        apply h10
        have hphi := congrArg cycPhi heq
        simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hphi
        have : cycPhi a + 1 = cycPhi a + 0 := by rw [add_zero]; exact hphi
        exact add_left_cancel_iff.mp this
      · simp only [cycPhi, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, sub_eq_add_neg]
        rw [add_neg_cancel_right]
  -- Every vertex occurs in the path.
  obtain ⟨i, hi⟩ := hg_surj a'
  have hi' : f i.val = a' := hi
  have ht : i.val < k := i.isLt
  have ht0 : i.val ≠ 0 := by
    intro h0
    apply ha'ne_a
    rw [← hi', h0, hf.start]
  have ht1 : i.val ≠ 1 := by
    intro h1
    apply ha'ne_f1
    rw [← hi', h1]
  have hadj_a' : (Jg k 1).Adj a a' := (adj_iff_cycPhi hk3 a a').mpr ha'phi
  by_cases hlast : i.val = k - 1
  · have hab : a' = b := by
      rw [← hi', hlast]
      exact hf.stop
    rwa [hab] at hadj_a'
  · -- The interior case: both path neighbours of `a'` at `i` are cycle
    -- neighbours of `a'`, and `a` is one of the two cycle neighbours of `a'`.
    exfalso
    have ht1pos : 1 ≤ i.val := by omega
    have htnext : i.val + 1 < k := by omega
    have hadj_prev : (Jg k 1).Adj (f (i.val - 1)) a' := by
      have h := hf.adj (i.val - 1) (by omega)
      rw [Nat.sub_add_cancel ht1pos, hi'] at h
      exact h
    have hadj_next : (Jg k 1).Adj a' (f (i.val + 1)) := by
      have h := hf.adj i.val htnext
      rwa [hi'] at h
    have hprev := (adj_iff_cycPhi hk3 (f (i.val - 1)) a').mp hadj_prev
    have hprev' : cycPhi (f (i.val - 1)) = cycPhi a' + 1 ∨
        cycPhi (f (i.val - 1)) = cycPhi a' - 1 := by
      rcases hprev with h | h
      · exact Or.inr (by rw [h]; simp)
      · exact Or.inl (by rw [h]; simp)
    have hnext := (adj_iff_cycPhi hk3 a' (f (i.val + 1))).mp hadj_next
    have hne : cycPhi (f (i.val - 1)) ≠ cycPhi (f (i.val + 1)) := by
      intro heq
      have hfeq : f (i.val - 1) = f (i.val + 1) := cycPhi_injective heq
      have := hf.inj (i.val - 1) (i.val + 1) (by omega) htnext hfeq
      omega
    have hpm'' : cycPhi a' + 1 ≠ cycPhi a' - 1 := by
      intro hc
      apply hpm
      have hcc : cycPhi a' + 1 = cycPhi a' + -1 := by
        rw [sub_eq_add_neg] at hc; exact hc
      exact add_left_cancel_iff.mp hcc
    have hclaim : cycPhi a = cycPhi (f (i.val - 1)) ∨
        cycPhi a = cycPhi (f (i.val + 1)) := by
      by_contra hcon
      push_neg at hcon
      rcases hprev' with hP | hP <;> rcases hnext with hN | hN <;>
        rcases ha_rel with hA | hA <;> simp_all
    rcases hclaim with hEq | hEq
    · have hfeq : a = f (i.val - 1) := cycPhi_injective hEq
      have h0eq : f 0 = f (i.val - 1) := by rw [hf.start, hfeq]
      have := hf.inj 0 (i.val - 1) (by omega) (by omega) h0eq
      omega
    · have hfeq : a = f (i.val + 1) := cycPhi_injective hEq
      have h0eq : f 0 = f (i.val + 1) := by rw [hf.start, hfeq]
      have := hf.inj 0 (i.val + 1) (by omega) htnext h0eq
      omega
