-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_empty_W_impossible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:28.675051+00:00
-- url     : https://prove2.me/submissions/e85269d6-52e9-4792-812e-01ff8b66c6a9

import Mathlib

set_option autoImplicit false

namespace FullHolantF627E

variable {n : ℕ}

def e2 (p q : Fin n) : Fin n → Bool :=
  Function.update (Function.update (fun _ : Fin n => false) p true) q true

def C (f : (Fin n → Bool) → ℂ) (i j : Fin n) (s : ℂ) (x : Fin n → Bool) : ℂ :=
  f (Function.update (Function.update x i false) j false) -
    s * f (Function.update (Function.update x i true) j true)

def HM_unused (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
    (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
    ∀ s ∈ Φ, (∃ x, C f i j s x ≠ 0) →
      ∀ x, (C f i j s x ≠ 0 ↔ ∀ a, a ≠ i → a ≠ j → x a = x (σ a))

theorem e2_apply (p q k : Fin n) : e2 p q k = true ↔ k = p ∨ k = q := by
  unfold e2
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [hp, hq]

theorem e2_comm (p q : Fin n) : e2 p q = e2 q p := by
  funext k
  rw [Bool.eq_iff_iff, e2_apply, e2_apply, or_comm]

theorem upd_false (x : Fin n → Bool) (i j : Fin n) (hi : x i = false) (hj : x j = false) :
    Function.update (Function.update x i false) j false = x := by
  funext k
  by_cases hkj : k = j
  · subst hkj; rw [Function.update_self, hj]
  · by_cases hki : k = i
    · subst hki; rw [Function.update_of_ne hkj, Function.update_self, hi]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hki]

theorem e2_false (p q k : Fin n) (hp : k ≠ p) (hq : k ≠ q) : e2 p q k = false := by
  rw [← Bool.not_eq_true, e2_apply]; rintro (h | h); exact hp h; exact hq h

theorem upd_true_apply (x : Fin n → Bool) (i j k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
    Function.update (Function.update x i true) j true k = x k := by
  rw [Function.update_of_ne hj, Function.update_of_ne hi]


theorem quad_three (α β γ s₁ s₂ s₃ : ℂ) (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (e1 : α * s₁ ^ 2 + β * s₁ + γ = 0) (e2 : α * s₂ ^ 2 + β * s₂ + γ = 0)
    (e3 : α * s₃ ^ 2 + β * s₃ + γ = 0) : α = 0 := by
  have d12 : (s₁ - s₂) * (α * (s₁ + s₂) + β) = 0 := by linear_combination e1 - e2
  have d13 : (s₁ - s₃) * (α * (s₁ + s₃) + β) = 0 := by linear_combination e1 - e3
  have f12 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
  have f13 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
  have : (s₂ - s₃) * α = 0 := by linear_combination f12 - f13
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)

/-- `e_p + e_{σ p}` lies in the matching coset of an involution `σ`. -/
theorem e2_coset (σ : Fin n → Fin n) (i j p : Fin n)
    (hσp : ∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a)
    (hpi : p ≠ i) (hpj : p ≠ j) :
    ∀ a, a ≠ i → a ≠ j → e2 p (σ p) a = e2 p (σ p) (σ a) := by
  have hσqp : σ (σ p) = p := (hσp p hpi hpj).2.2.2
  intro a hai haj
  by_cases hap : a = p
  · subst hap
    rw [(e2_apply _ _ _).mpr (Or.inl rfl), (e2_apply _ _ _).mpr (Or.inr rfl)]
  · by_cases haq : a = σ p
    · subst haq; rw [hσqp]
      rw [(e2_apply _ _ _).mpr (Or.inl rfl), (e2_apply _ _ _).mpr (Or.inr rfl)]
    · rw [e2_false p (σ p) a hap haq]
      symm
      apply e2_false
      · intro h; apply haq; rw [← (hσp a hai haj).2.2.2, h]
      · intro h; apply hap; rw [← (hσp a hai haj).2.2.2, h, hσqp]

end FullHolantF627E

open FullHolantF627E in
theorem solution {n : ℕ} (hn : 6 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hF0 : f (fun _ => false) ≠ 0)
    (hW0 : ∀ p q : Fin n, p ≠ q →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) = 0)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
      (∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a))) ∧
      (∀ s ∈ Φ, ∀ p q : Fin n, p ≠ i → p ≠ j → q ≠ i → q ≠ j → q ≠ p → q ≠ σ p →
        let c : (Fin n → Bool) → ℂ := fun x =>
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true)
        let ep := Function.update (Function.update (fun _ : Fin n => false) p true) (σ p) true
        let eq := Function.update (Function.update (fun _ : Fin n => false) q true) (σ q) true
        c (fun _ => false) * c (Function.update (Function.update ep q true) (σ q) true) =
          c ep * c eq)) :
    False := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  obtain ⟨σ, hσp, hσ, hrank⟩ := hmatch i j hij
  -- two residual matching edges `{p, σ p}` and `{q, σ q}`
  let p : Fin n := ⟨2, by omega⟩
  have hpi : p ≠ i := by simp [p, i, Fin.ext_iff]
  have hpj : p ≠ j := by simp [p, j, Fin.ext_iff]
  obtain ⟨hσpp, hσpi, hσpj, hσσp⟩ := hσp p hpi hpj
  obtain ⟨q, hqi, hqj, hqp, hqσp⟩ : ∃ q : Fin n, q ≠ i ∧ q ≠ j ∧ q ≠ p ∧ q ≠ σ p := by
    classical
    have hcard : 0 < (Finset.univ \ {i, j, p, σ p} : Finset (Fin n)).card := by
      have h4 : ({i, j, p, σ p} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {i, j, p, σ p}
      rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hq
    exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  obtain ⟨hσqq, hσqi, hσqj, hσσq⟩ := hσp q hqi hqj
  -- the contraction is nonzero at every phase, since its constant coefficient is `a_∅`
  have upd0 : Function.update (Function.update (fun _ : Fin n => false) i false) j false =
      fun _ => false := upd_false _ i j rfl rfl
  have hnz : ∀ s ∈ Φ, ∃ x : Fin n → Bool,
      f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0 := by
    intro s _
    refine ⟨fun _ => false, ?_⟩
    rw [upd0]
    have := hW0 i j hij
    unfold e2 at this
    rw [this, mul_zero, sub_zero]; exact hF0
  -- coefficient at a matching edge: `c(e) = -s a_{ij ∪ e}`
  have edge : ∀ s ∈ Φ, ∀ r : Fin n, r ≠ i → r ≠ j →
      f (Function.update (Function.update (e2 r (σ r)) i false) j false) -
        s * f (Function.update (Function.update (e2 r (σ r)) i true) j true) =
        -(s * f (Function.update (Function.update (e2 r (σ r)) i true) j true)) ∧
      -(s * f (Function.update (Function.update (e2 r (σ r)) i true) j true)) ≠ 0 := by
    intro s hs r hri hrj
    obtain ⟨hσrr, hσri, hσrj, -⟩ := hσp r hri hrj
    have hup : Function.update (Function.update (e2 r (σ r)) i false) j false = e2 r (σ r) :=
      upd_false _ i j (e2_false r (σ r) i (Ne.symm hri) (Ne.symm hσri))
        (e2_false r (σ r) j (Ne.symm hrj) (Ne.symm hσrj))
    have hz : f (e2 r (σ r)) = 0 := hW0 r (σ r) (Ne.symm hσrr)
    have heq : f (Function.update (Function.update (e2 r (σ r)) i false) j false) -
        s * f (Function.update (Function.update (e2 r (σ r)) i true) j true) =
        -(s * f (Function.update (Function.update (e2 r (σ r)) i true) j true)) := by
      rw [hup, hz, zero_sub]
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact (hσ s hs (hnz s hs) _).mpr (e2_coset σ i j r hσp hri hrj)
  -- the two-bit rank-one identity is a quadratic in the phase
  set A := f (Function.update (Function.update (e2 p (σ p)) i true) j true) with hA
  set B := f (Function.update (Function.update (e2 q (σ q)) i true) j true) with hB
  set x := Function.update (Function.update (e2 p (σ p)) q true) (σ q) true with hx
  have hxi : x i = false := by
    rw [hx, upd_true_apply _ _ _ _ (Ne.symm hqi) (Ne.symm hσqi)]
    exact e2_false p (σ p) i (Ne.symm hpi) (Ne.symm hσpi)
  have hxj : x j = false := by
    rw [hx, upd_true_apply _ _ _ _ (Ne.symm hqj) (Ne.symm hσqj)]
    exact e2_false p (σ p) j (Ne.symm hpj) (Ne.symm hσpj)
  have hx0 : Function.update (Function.update x i false) j false = x := upd_false x i j hxi hxj
  have quad : ∀ s ∈ Φ, (A * B) * s ^ 2 + (f (fun _ => false) *
      f (Function.update (Function.update x i true) j true)) * s +
      (-(f (fun _ => false) * f x)) = 0 := by
    intro s hs
    have hr := hrank s hs p q hpi hpj hqi hqj hqp hqσp
    simp only at hr
    have h0 : f (Function.update (Function.update (fun _ : Fin n => false) i false) j false) -
        s * f (Function.update (Function.update (fun _ : Fin n => false) i true) j true) =
        f (fun _ => false) := by
      rw [upd0]
      have := hW0 i j hij
      unfold e2 at this
      rw [this, mul_zero, sub_zero]
    have ep := (edge s hs p hpi hpj).1
    have eq' := (edge s hs q hqi hqj).1
    unfold e2 at ep eq' hA hB hx
    rw [h0, ep, eq', ← hx, hx0] at hr
    rw [hA, hB]
    linear_combination -hr
  have hAB : A * B = 0 := quad_three _ _ _ s₁ s₂ s₃ h12 h23 h13
    (quad s₁ h₁) (quad s₂ h₂) (quad s₃ h₃)
  have hA0 : A ≠ 0 := by
    intro h; apply (edge s₁ h₁ p hpi hpj).2; rw [← hA, h, mul_zero, neg_zero]
  have hB0 : B ≠ 0 := by
    intro h; apply (edge s₁ h₁ q hqi hqj).2; rw [← hB, h, mul_zero, neg_zero]
  exact mul_ne_zero hA0 hB0 hAB
