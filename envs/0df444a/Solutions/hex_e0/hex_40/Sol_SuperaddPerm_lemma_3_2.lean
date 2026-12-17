-- Prove2me | solution 1 for SuperaddPerm.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:52:40.937037+00:00
-- url     : https://prove2.me/submissions/f8435300-043c-4b9b-82c1-36ee4554dfc1

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

set_option autoImplicit false

open SuperaddPerm
open Matrix


private lemma entry_eq' (ω : ℂ) (hω0 : ω ≠ 0) (hstar : star ω = ω⁻¹) (s a b c d : ℕ) :
    ω ^ (s * (a * c)) * star (ω ^ (s * (a * d))) * ω ^ (s * (b * d)) *
        star (ω ^ (s * (b * c))) =
      (ω ^ (((a : ℤ) - b) * ((c : ℤ) - d))) ^ s := by
  rw [star_pow, star_pow, hstar, inv_pow, inv_pow]
  rw [← zpow_natCast ω (s * (a * c)), ← zpow_natCast ω (s * (a * d)),
    ← zpow_natCast ω (s * (b * d)), ← zpow_natCast ω (s * (b * c)), ← _root_.zpow_neg, ← _root_.zpow_neg,
    ← zpow_add₀ hω0, ← zpow_add₀ hω0, ← zpow_add₀ hω0, ← zpow_natCast (ω ^ _) s, ← _root_.zpow_mul]
  congr 1
  push_cast
  ring

private lemma idx_le' (k : ℕ) (a b : Fin k) : a.val + k * b.val ≤ k ^ 2 - 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : a.val + k * b.val + 1 ≤ k ^ 2 := by
    have : a.val + 1 ≤ k := ha
    have : k * b.val + k ≤ k * k := by
      have : b.val + 1 ≤ k := hb
      nlinarith
    nlinarith
  omega

private lemma idx_inj' (k : ℕ) (a b a' b' : Fin k) (h : a.val + k * b.val = a'.val + k * b'.val) :
    a = a' ∧ b = b' := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hmod := congrArg (· % k) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a'.isLt] at hmod
  have hdiv := congrArg (· / k) h
  simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt a'.isLt,
    zero_add] at hdiv
  exact ⟨Fin.ext hmod, Fin.ext hdiv⟩

/-- Lemma 3.2 (Rectangle trace identity), arXiv:2608.25961v2, p. 19. For the clock phase unitaries
`R_{α,β} = Z_ℓ^{κ(α) µ(β)}`, `ℓ = (k² − 1)(m² − 1) + 1`, and all `α₀, α₁ ∈ A_k`, `β₀, β₁ ∈ B_m`:
`tr_ℓ(R_{α₁,β₀} R*_{α₁,β₁} R_{α₀,β₁} R*_{α₀,β₀}) = 1_{α₀ = α₁ or β₀ = β₁}` (115); equivalently the
normalized trace vanishes whenever `α₀ ≠ α₁` and `β₀ ≠ β₁` (116). -/
theorem solution (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    RectangleIdentity (clockR k m) ∧
    ∀ (α₀ α₁ : Ak k) (β₀ β₁ : Bm m), α₀ ≠ α₁ → β₀ ≠ β₁ →
      ntr (clockR k m (α₁, β₀) * star (clockR k m (α₁, β₁)) * clockR k m (α₀, β₁) *
        star (clockR k m (α₀, β₀))) = 0  := by
  set ℓ := clockL k m with hℓ
  have hℓpos : 0 < ℓ := by simp [hℓ, clockL]
  have hprim : IsPrimitiveRoot (rootOfUnity ℓ) ℓ := by
    rw [rootOfUnity]
    exact Complex.isPrimitiveRoot_exp ℓ hℓpos.ne'
  have hω0 : rootOfUnity ℓ ≠ 0 := hprim.ne_zero hℓpos.ne'
  have hstar : star (rootOfUnity ℓ) = (rootOfUnity ℓ)⁻¹ := by
    rw [rootOfUnity, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, map_ofNat]
    ring
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have key : ∀ (α₀ α₁ : Ak k) (β₀ β₁ : Bm m),
      ntr (clockR k m (α₁, β₀) * star (clockR k m (α₁, β₁)) * clockR k m (α₀, β₁) *
        star (clockR k m (α₀, β₀))) = if α₀ = α₁ ∨ β₀ = β₁ then 1 else 0 := by
    intro α₀ α₁ β₀ β₁
    set a := α₁.1.val + k * α₁.2.val with ha
    set b := α₀.1.val + k * α₀.2.val with hb
    set c := β₀.1.val + m * β₀.2.val with hc
    set d := β₁.1.val + m * β₁.2.val with hd
    set E : ℤ := ((a : ℤ) - b) * ((c : ℤ) - d) with hE
    have hmat : clockR k m (α₁, β₀) * star (clockR k m (α₁, β₁)) * clockR k m (α₀, β₁) *
        star (clockR k m (α₀, β₀)) =
        Matrix.diagonal (fun s : Fin ℓ => (rootOfUnity ℓ ^ E) ^ s.val) := by
      simp only [clockR, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      exact entry_eq' (rootOfUnity ℓ) hω0 hstar s.val a b c d
    rw [ntr, hmat, Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range (fun i => (rootOfUnity ℓ ^ E) ^ i) ℓ]
    by_cases hz : rootOfUnity ℓ ^ E = 1
    · have hdvd := (hprim.zpow_eq_one_iff_dvd E).1 hz
      have hale : a ≤ k ^ 2 - 1 := idx_le' k α₁.1 α₁.2
      have hble : b ≤ k ^ 2 - 1 := idx_le' k α₀.1 α₀.2
      have hcle : c ≤ m ^ 2 - 1 := idx_le' m β₀.1 β₀.2
      have hdle : d ≤ m ^ 2 - 1 := idx_le' m β₁.1 β₁.2
      have hab : |(a : ℤ) - b| ≤ ((k ^ 2 - 1 : ℕ) : ℤ) := by
        rw [abs_sub_le_iff]
        constructor <;> omega
      have hcd : |(c : ℤ) - d| ≤ ((m ^ 2 - 1 : ℕ) : ℤ) := by
        rw [abs_sub_le_iff]
        constructor <;> omega
      have hlt : |E| < (ℓ : ℤ) := by
        rw [hE, abs_mul]
        have h1 : |(a : ℤ) - b| * |(c : ℤ) - d| ≤
            ((k ^ 2 - 1 : ℕ) : ℤ) * ((m ^ 2 - 1 : ℕ) : ℤ) :=
          mul_le_mul hab hcd (abs_nonneg _) (by positivity)
        have h2 : (ℓ : ℤ) = ((k ^ 2 - 1 : ℕ) : ℤ) * ((m ^ 2 - 1 : ℕ) : ℤ) + 1 := by
          rw [hℓ, clockL]
          push_cast
          ring
        linarith
      have hE0 : E = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
      have hcond : α₀ = α₁ ∨ β₀ = β₁ := by
        rw [hE, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hE0
        rcases hE0 with h | h
        · left
          have h' : a = b := by exact_mod_cast h
          obtain ⟨e1, e2⟩ := idx_inj' k α₁.1 α₁.2 α₀.1 α₀.2 h'
          exact (Prod.ext e1 e2).symm
        · right
          have h' : c = d := by exact_mod_cast h
          obtain ⟨e1, e2⟩ := idx_inj' m β₀.1 β₀.2 β₁.1 β₁.2 h'
          exact Prod.ext e1 e2
      rw [if_pos hcond, hz]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓpos.ne'
      have h' : ((clockL k m : ℕ) : ℂ) = (ℓ : ℂ) := by rw [hℓ]
      rw [h', div_self this]
    · have hcond : ¬ (α₀ = α₁ ∨ β₀ = β₁) := by
        intro hc'
        apply hz
        rcases hc' with h | h
        · have : a = b := by rw [ha, hb, h]
          rw [hE, this, sub_self, zero_mul, zpow_zero]
        · have : c = d := by rw [hc, hd, h]
          rw [hE, this, sub_self, mul_zero, zpow_zero]
      rw [if_neg hcond, geom_sum_eq hz]
      have hpow : (rootOfUnity ℓ ^ E) ^ ℓ = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hprim.pow_eq_one,
          _root_.one_zpow]
      rw [hpow, sub_self, zero_div, zero_div]
  refine ⟨key, fun α₀ α₁ β₀ β₁ h1 h2 => ?_⟩
  rw [key]
  simp [h1, h2]
