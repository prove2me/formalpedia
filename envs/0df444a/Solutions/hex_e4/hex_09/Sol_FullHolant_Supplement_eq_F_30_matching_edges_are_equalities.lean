-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_30_matching_edges_are_equalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:14.43398+00:00
-- url     : https://prove2.me/submissions/f103feff-207a-4294-ab07-3408ff6402be

import Mathlib

set_option autoImplicit false

namespace FullHolantF30

theorem e2_apply {n : ℕ} (p q k : Fin n) :
    Function.update (Function.update (fun _ : Fin n => false) p true) q true k = true ↔
      k = p ∨ k = q := by
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [hp, hq]

theorem two_phase (A B s t : ℂ) (hA : A ≠ 0) (hst : s ≠ t) (h1 : A - s * B = 0)
    (h2 : A - t * B = 0) : False := by
  have hB : (s - t) * B = 0 := by linear_combination h2 - h1
  have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hst)
  apply hA; rw [hB0, mul_zero, sub_zero] at h1; exact h1

/-- Among three distinct phases, one avoids two affine conditions with nonzero constant terms. -/
theorem three_phase (A₁ B₁ A₂ B₂ s₁ s₂ s₃ : ℂ) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) :
    ∃ s ∈ ({s₁, s₂, s₃} : Set ℂ), A₁ - s * B₁ ≠ 0 ∧ A₂ - s * B₂ ≠ 0 := by
  by_contra hc
  push Not at hc
  have c1 := hc s₁ (by simp)
  have c2 := hc s₂ (by simp)
  have c3 := hc s₃ (by simp)
  by_cases a1 : A₁ - s₁ * B₁ = 0 <;> by_cases a2 : A₁ - s₂ * B₁ = 0 <;>
    by_cases a3 : A₁ - s₃ * B₁ = 0
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h13 a1 a3
  · exact two_phase _ _ _ _ hA₂ h23 (c2 a2) (c3 a3)
  · exact two_phase _ _ _ _ hA₁ h23 a2 a3
  · exact two_phase _ _ _ _ hA₂ h13 (c1 a1) (c3 a3)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)

end FullHolantF30

open FullHolantF30 in
theorem solution {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) (p q : Fin n) (hpq : p ≠ q)
    (hW : f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0) :
    ∀ z : Fin n → Bool, f z ≠ 0 → z p = z q := by
  classical
  intro z hz
  by_contra hzpq
  -- two equal coordinates outside {p, q}
  have hcard : 2 < (Finset.univ \ {p, q} : Finset (Fin n)).card := by
    have h2 : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {p, q}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at ha hb hc
  obtain ⟨i, j, hi, hj, hij, hzij⟩ : ∃ i j : Fin n, (i ≠ p ∧ i ≠ q) ∧ (j ≠ p ∧ j ≠ q) ∧ i ≠ j ∧
      z i = z j := by
    by_cases e1 : z a = z b
    · exact ⟨a, b, ha, hb, hab, e1⟩
    · by_cases e2 : z a = z c
      · exact ⟨a, c, ha, hc, hac, e2⟩
      · refine ⟨b, c, hb, hc, hbc, ?_⟩
        revert e1 e2; cases z a <;> cases z b <;> cases z c <;> simp
  obtain ⟨σ, hσfix, hσ⟩ := hmatch i j hij
  have upd0 : Function.update (Function.update (fun _ : Fin n => false) i false) j false =
      fun _ => false := by funext k; simp [Function.update_apply]
  have hpi : p ≠ i := fun h => hi.1 h.symm
  have hpj : p ≠ j := fun h => hj.1 h.symm
  have hqi : q ≠ i := fun h => hi.2 h.symm
  have hqj : q ≠ j := fun h => hj.2 h.symm
  -- the (i, j)-matching pairs p with q
  have hσp : σ p = q := by
    set x := Function.update (Function.update (fun _ : Fin n => false) p true) q true with hx
    have ex0 : Function.update (Function.update x i false) j false = x := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        symm
        rw [← Bool.not_eq_true, hx, e2_apply]
        rintro (h | h)
        · exact hpj h.symm
        · exact hqj h.symm
      · by_cases hki : k = i
        · subst hki
          rw [Function.update_of_ne hkj, Function.update_self]
          symm
          rw [← Bool.not_eq_true, hx, e2_apply]
          rintro (h | h)
          · exact hpi h.symm
          · exact hqi h.symm
        · rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    obtain ⟨s, hsΦ', hs0, hsx⟩ := three_phase (f (fun _ => false))
      (f (Function.update (Function.update (fun _ : Fin n => false) i true) j true))
      (f x) (f (Function.update (Function.update x i true) j true)) s₁ s₂ s₃ hF0 hW h12 h23 h13
    have hsΦ : s ∈ Φ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsΦ'
      rcases hsΦ' with rfl | rfl | rfl <;> assumption
    have hnz : ∃ y : Fin n → Bool,
        f (Function.update (Function.update y i false) j false) -
          s * f (Function.update (Function.update y i true) j true) ≠ 0 :=
      ⟨fun _ => false, by rw [upd0]; exact hs0⟩
    have hxs' : f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0 := by rw [ex0]; exact hsx
    have hcos := (hσ s hsΦ hnz x).mp hxs' p hpi hpj
    have hxp : x p = true := (e2_apply p q p).mpr (Or.inl rfl)
    rw [hxp, eq_comm, hx, e2_apply] at hcos
    rcases hcos with h | h
    · exact absurd h (hσfix p hpi hpj)
    · exact h
  -- the residual string of z vanishes at every phase
  have hvan : ∀ s ∈ Φ, f (Function.update (Function.update z i false) j false) -
      s * f (Function.update (Function.update z i true) j true) = 0 := by
    intro s hs
    by_contra hne
    have hcos := (hσ s hs ⟨z, hne⟩ z).mp hne p hpi hpj
    rw [hσp] at hcos
    exact hzpq hcos
  have hlift : f (Function.update (Function.update z i true) j true) = 0 := by
    by_contra h
    exact two_phase _ _ _ _ (by
      intro h0
      have := hvan s₁ h₁
      rw [h0, zero_sub, neg_eq_zero] at this
      exact h ((mul_eq_zero.mp this).resolve_left (by
        intro hs1
        have := hvan s₂ h₂
        rw [h0, zero_sub, neg_eq_zero] at this
        exact h ((mul_eq_zero.mp this).resolve_left (by rw [← hs1]; exact Ne.symm h12))))) h12
      (hvan s₁ h₁) (hvan s₂ h₂) |>.elim
  have hlift0 : f (Function.update (Function.update z i false) j false) = 0 := by
    have := hvan s₁ h₁
    rw [hlift, mul_zero, sub_zero] at this
    exact this
  have hzself : Function.update (Function.update z i (z i)) j (z j) = z := by
    rw [Function.update_eq_self, Function.update_eq_self]
  apply hz
  rw [← hzself]
  rcases hb' : z i with _ | _
  · rw [← hzij, hb']; exact hlift0
  · rw [← hzij, hb']; exact hlift
