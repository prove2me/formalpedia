-- Prove2me | solution 1 for SuperaddPerm.sec44_rectangle_identity
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:44:55.842599+00:00
-- url     : https://prove2.me/submissions/6648f604-715c-4e7e-ab68-189977bddedb

import Mathlib
import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics
import Theorems.hex_4d.hex_42.Thm_SuperaddPerm_theorem_3_4

set_option autoImplicit false
set_option linter.unusedSectionVars false

open SuperaddPerm
open Matrix

namespace Sec44Proof

variable {n : ℕ}

lemma zeta_prim (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (rootOfUnity n) n := by
  unfold rootOfUnity
  exact Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow_eq (n : ℕ) (hn : n ≠ 0) (x y : ℕ) (h : (x : ZMod n) = (y : ZMod n)) :
    rootOfUnity n ^ x = rootOfUnity n ^ y := by
  have hp := zeta_prim n hn
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod x n, ← Nat.div_add_mod y n, pow_add, pow_add, pow_mul, pow_mul,
    hp.pow_eq_one, one_pow, one_pow, h]

lemma zeta_pow_ne_zero (n : ℕ) (x : ℕ) : rootOfUnity n ^ x ≠ 0 := by
  unfold rootOfUnity
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

lemma star_zeta_pow (n : ℕ) (hn : n ≠ 0) (x y : ℕ) (h : (x : ZMod n) + (y : ZMod n) = 0) :
    star (rootOfUnity n ^ x) = rootOfUnity n ^ y := by
  have hp := zeta_prim n hn
  have hnorm : ‖rootOfUnity n ^ x‖ = 1 := by
    rw [norm_pow, hp.norm'_eq_one hn, one_pow]
  have hz : rootOfUnity n ^ x * rootOfUnity n ^ y = 1 := by
    rw [← pow_add, ← one_pow 1]
    have : ((x + y : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by push_cast; exact h
    rw [zeta_pow_eq n hn (x + y) 0 this, pow_zero, one_pow]
  have hstar : star (rootOfUnity n ^ x) * rootOfUnity n ^ x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
    simp
  calc star (rootOfUnity n ^ x) = star (rootOfUnity n ^ x) * (rootOfUnity n ^ x * rootOfUnity n ^ y) := by
        rw [hz, mul_one]
    _ = rootOfUnity n ^ y := by rw [← mul_assoc, hstar, one_mul]

lemma cast_val_add (a b : Fin n) :
    (((a + b : Fin n).val : ℕ) : ZMod n) = ((a.val : ℕ) : ZMod n) + ((b.val : ℕ) : ZMod n) := by
  rw [Fin.val_add, ZMod.natCast_mod]
  push_cast
  ring

lemma cast_val_neg (a : Fin n) :
    (((-a : Fin n).val : ℕ) : ZMod n) = -((a.val : ℕ) : ZMod n) := by
  rw [Fin.val_neg', ZMod.natCast_mod, Nat.cast_sub a.isLt.le, ZMod.natCast_self, zero_sub]

lemma weyl_mul (hn : n ≠ 0) (a b a' b' : Fin n) :
    weyl n a b * weyl n a' b' = rootOfUnity n ^ (b.val * a'.val) • weyl n (a + a') (b + b') := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [weyl]
  rw [Finset.sum_eq_single (j + a')]
  · have hc : (i = j + a' + a) ↔ (i = j + (a + a')) := by
      rw [add_assoc, add_comm a' a]
    by_cases hi : i = j + (a + a')
    · rw [if_pos (hc.mpr hi), if_pos rfl, if_pos hi, smul_eq_mul, ← pow_add, ← pow_add]
      apply zeta_pow_eq n hn
      push_cast
      rw [cast_val_add, cast_val_add]
      ring
    · rw [if_neg (fun h => hi (hc.mp h)), if_neg hi, zero_mul, smul_zero]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma weyl_star (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    star (weyl n a b) = rootOfUnity n ^ (a.val * b.val) • weyl n (-a) (-b) := by
  ext i j
  rw [Matrix.star_apply, Matrix.smul_apply]
  simp only [weyl]
  have hc : (j = i + a) ↔ (i = j + -a) := by
    constructor
    · intro h
      rw [h, add_neg_cancel_right]
    · intro h
      rw [h, neg_add_cancel_right]
  by_cases hi : i = j + -a
  · rw [if_pos (hc.mpr hi), if_pos hi, smul_eq_mul, ← pow_add]
    apply star_zeta_pow n hn
    have hj : j = i + a := hc.mpr hi
    push_cast
    rw [cast_val_neg, hj, cast_val_add]
    ring
  · rw [if_neg (fun h => hi (hc.mp h)), if_neg hi, star_zero, smul_zero]

lemma weyl_zero (n : ℕ) [NeZero n] : weyl n 0 0 = 1 := by
  ext i j
  simp only [weyl, add_zero, Fin.val_zero, zero_mul, pow_zero, Matrix.one_apply]

lemma weyl_unitary (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    weyl n a b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, weyl_star hn, Matrix.mul_smul, weyl_mul hn, smul_smul,
    add_neg_cancel, add_neg_cancel, weyl_zero, ← pow_add]
  have : rootOfUnity n ^ (a.val * b.val + b.val * (-a).val) = 1 := by
    rw [← pow_zero (rootOfUnity n)]
    apply zeta_pow_eq n hn
    push_cast
    rw [cast_val_neg]
    ring
  rw [this, one_smul]

lemma weyl_unitary' (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    star (weyl n a b) * weyl n a b = 1 := by
  have h := weyl_unitary hn a b
  rw [Matrix.mem_unitaryGroup_iff'] at h
  exact h

lemma weyl_unitary'' (hn : n ≠ 0) [NeZero n] (a b : Fin n) :
    weyl n a b * star (weyl n a b) = 1 := by
  have h := weyl_unitary hn a b
  rw [Matrix.mem_unitaryGroup_iff] at h
  exact h

/-- The trace of a Weyl matrix. -/
lemma trace_weyl (hn : 1 < n) [NeZero n] (a b : Fin n) :
    (weyl n a b).trace = if a = 0 ∧ b = 0 then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  unfold Matrix.trace
  simp only [Matrix.diag, weyl]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, if_true, true_and]
    have hsum : ∑ j : Fin n, rootOfUnity n ^ (b.val * j.val) =
        ∑ j ∈ Finset.range n, (rootOfUnity n ^ b.val) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (rootOfUnity n ^ b.val) ^ j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul]
    rw [hsum]
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [if_neg hb]
      have hp := zeta_prim n hn0
      have hne : rootOfUnity n ^ b.val ≠ 1 := by
        apply hp.pow_ne_one_of_pos_of_lt
        · exact fun h => hb (Fin.ext h)
        · exact b.isLt
      have h1 : (rootOfUnity n ^ b.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
      rw [geom_sum_eq hne, h1, sub_self, zero_div]
  · have : ∀ j : Fin n, ¬ (j = j + a) := by
      intro j h
      apply ha
      have := congrArg (fun x => x - j) h
      simpa using this.symm
    simp only [this, if_false, Finset.sum_const_zero]
    rw [if_neg (fun h => ha h.1)]

/-- Four Weyl matrices multiply to a phase times one Weyl matrix. -/
lemma weyl_four (hn : n ≠ 0) [NeZero n] (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : Fin n) :
    ∃ c : ℂ, weyl n x₁ y₁ * star (weyl n x₂ y₂) * weyl n x₃ y₃ * star (weyl n x₄ y₄) =
      c • weyl n (x₁ + -x₂ + x₃ + -x₄) (y₁ + -y₂ + y₃ + -y₄) := by
  rw [weyl_star hn, weyl_star hn]
  simp only [Matrix.mul_smul, Matrix.smul_mul, weyl_mul hn, smul_smul]
  exact ⟨_, rfl⟩


lemma nonres : ∀ z : ZMod 197, z ^ 2 ≠ 2 := by
  haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  intro z hz
  have h2 : IsSquare (2 : ZMod 197) := ⟨z, by rw [← hz, sq]⟩
  rw [ZMod.exists_sq_eq_two_iff (by norm_num)] at h2
  norm_num at h2

lemma field_key (P Q X Y : ZMod 197) (h1 : P * X + 2 * Q * Y = 0) (h2 : P * Y + Q * X = 0) :
    (P = 0 ∧ Q = 0) ∨ (X = 0 ∧ Y = 0) := by
  haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  have hP : P * (X ^ 2 - 2 * Y ^ 2) = 0 := by linear_combination X * h1 - 2 * Y * h2
  have hQ : Q * (X ^ 2 - 2 * Y ^ 2) = 0 := by linear_combination X * h2 - Y * h1
  by_cases hD : X ^ 2 - 2 * Y ^ 2 = 0
  · right
    by_cases hY : Y = 0
    · subst hY
      have : X ^ 2 = 0 := by linear_combination hD
      exact ⟨pow_eq_zero_iff (by norm_num) |>.mp this, rfl⟩
    · exfalso
      apply nonres (X / Y)
      rw [div_pow]
      have hY2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
      rw [div_eq_iff hY2]
      linear_combination hD
  · left
    exact ⟨(mul_eq_zero.mp hP).resolve_right hD, (mul_eq_zero.mp hQ).resolve_right hD⟩

lemma fin_zero_iff (u : Fin 197) : u = 0 ↔ ((u.val : ℕ) : ZMod 197) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro rfl
    simp
  · intro h
    apply Fin.ext
    have := u.isLt
    have h' := Nat.eq_zero_of_dvd_of_lt h this
    simpa using h'

lemma cast_inj_lt {k : ℕ} (hk : k ≤ 197) (a b : Fin k)
    (h : ((a.val : ℕ) : ZMod 197) = ((b.val : ℕ) : ZMod 197)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext h

/-- The `x`-coordinate of `A_α B_β`. -/
def xf (ξ : Theta 195 39) : Fin 197 :=
  ⟨(ξ.1.1.val * ξ.2.1.val + 2 * ξ.1.2.val * ξ.2.2.val) % 197, Nat.mod_lt _ (by norm_num)⟩

/-- The `y`-coordinate of `A_α B_β`. -/
def yf (ξ : Theta 195 39) : Fin 197 :=
  ⟨(ξ.1.1.val * ξ.2.2.val + ξ.1.2.val * ξ.2.1.val) % 197, Nat.mod_lt _ (by norm_num)⟩

lemma R185_eq (ξ : Theta 195 39) : R185 ξ = weyl 197 (xf ξ) (yf ξ) := rfl

lemma cast_xf (ξ : Theta 195 39) :
    (((xf ξ).val : ℕ) : ZMod 197) = ((ξ.1.1.val : ℕ) : ZMod 197) * ((ξ.2.1.val : ℕ) : ZMod 197) +
      2 * ((ξ.1.2.val : ℕ) : ZMod 197) * ((ξ.2.2.val : ℕ) : ZMod 197) := by
  unfold xf
  simp only [Fin.val_mk]
  rw [ZMod.natCast_mod]
  push_cast
  ring

lemma cast_yf (ξ : Theta 195 39) :
    (((yf ξ).val : ℕ) : ZMod 197) = ((ξ.1.1.val : ℕ) : ZMod 197) * ((ξ.2.2.val : ℕ) : ZMod 197) +
      ((ξ.1.2.val : ℕ) : ZMod 197) * ((ξ.2.1.val : ℕ) : ZMod 197) := by
  unfold yf
  simp only [Fin.val_mk]
  rw [ZMod.natCast_mod]
  push_cast
  ring

/-- A nondegenerate rectangle has a nonzero total Weyl index. -/
lemma total_ne_zero (α₀ α₁ : Ak 195) (β₀ β₁ : Bm 39)
    (h0 : xf (α₁, β₀) + -xf (α₁, β₁) + xf (α₀, β₁) + -xf (α₀, β₀) = 0)
    (h1 : yf (α₁, β₀) + -yf (α₁, β₁) + yf (α₀, β₁) + -yf (α₀, β₀) = 0) :
    α₀ = α₁ ∨ β₀ = β₁ := by
  rw [fin_zero_iff, cast_val_add, cast_val_add, cast_val_add, cast_val_neg, cast_val_neg,
    cast_xf, cast_xf, cast_xf, cast_xf] at h0
  rw [fin_zero_iff, cast_val_add, cast_val_add, cast_val_add, cast_val_neg, cast_val_neg,
    cast_yf, cast_yf, cast_yf, cast_yf] at h1
  simp only at h0 h1
  set a₀ : ZMod 197 := ((α₀.1.val : ℕ) : ZMod 197)
  set b₀ : ZMod 197 := ((α₀.2.val : ℕ) : ZMod 197)
  set a₁ : ZMod 197 := ((α₁.1.val : ℕ) : ZMod 197)
  set b₁ : ZMod 197 := ((α₁.2.val : ℕ) : ZMod 197)
  set c₀ : ZMod 197 := ((β₀.1.val : ℕ) : ZMod 197)
  set d₀ : ZMod 197 := ((β₀.2.val : ℕ) : ZMod 197)
  set c₁ : ZMod 197 := ((β₁.1.val : ℕ) : ZMod 197)
  set d₁ : ZMod 197 := ((β₁.2.val : ℕ) : ZMod 197)
  have e1 : (a₁ - a₀) * (c₀ - c₁) + 2 * (b₁ - b₀) * (d₀ - d₁) = 0 := by linear_combination h0
  have e2 : (a₁ - a₀) * (d₀ - d₁) + (b₁ - b₀) * (c₀ - c₁) = 0 := by linear_combination h1
  rcases field_key _ _ _ _ e1 e2 with ⟨hP, hQ⟩ | ⟨hX, hY⟩
  · left
    have ha : α₀.1 = α₁.1 := cast_inj_lt (by norm_num) _ _ (by linear_combination -hP)
    have hb : α₀.2 = α₁.2 := cast_inj_lt (by norm_num) _ _ (by linear_combination -hQ)
    exact Prod.ext ha hb
  · right
    have hc : β₀.1 = β₁.1 := cast_inj_lt (by norm_num) _ _ (by linear_combination hX)
    have hd : β₀.2 = β₁.2 := cast_inj_lt (by norm_num) _ _ (by linear_combination hY)
    exact Prod.ext hc hd

/-- The family (185) is a phase family. -/
lemma isPhaseFamily_R185 : IsPhaseFamily R185 := by
  refine ⟨fun ξ => weyl_unitary (by norm_num) _ _, ?_⟩
  intro α₀ α₁ β₀ β₁
  simp only [R185_eq]
  by_cases h : α₀ = α₁ ∨ β₀ = β₁
  · rw [if_pos h]
    have hprod : weyl 197 (xf (α₁, β₀)) (yf (α₁, β₀)) * star (weyl 197 (xf (α₁, β₁)) (yf (α₁, β₁))) *
        weyl 197 (xf (α₀, β₁)) (yf (α₀, β₁)) * star (weyl 197 (xf (α₀, β₀)) (yf (α₀, β₀))) = 1 := by
      rcases h with rfl | rfl
      · rw [Matrix.mul_assoc (weyl 197 _ _) (star _) (weyl 197 _ _), weyl_unitary' (by norm_num),
          Matrix.mul_one, weyl_unitary'' (by norm_num)]
      · rw [weyl_unitary'' (by norm_num), Matrix.one_mul, weyl_unitary'' (by norm_num)]
    rw [hprod]
    unfold ntr
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [if_neg h]
    obtain ⟨c, hc⟩ := weyl_four (n := 197) (by norm_num) (xf (α₁, β₀)) (yf (α₁, β₀)) (xf (α₁, β₁))
      (yf (α₁, β₁)) (xf (α₀, β₁)) (yf (α₀, β₁)) (xf (α₀, β₀)) (yf (α₀, β₀))
    rw [hc]
    unfold ntr
    rw [Matrix.trace_smul, trace_weyl (by norm_num)]
    rw [if_neg (fun hh => h (total_ne_zero α₀ α₁ β₀ β₁ hh.1 hh.2))]
    simp

end Sec44Proof

open Sec44Proof

/-- **Section 4.4, family (185) satisfies the rectangle trace identity** (arXiv:2608.25961v2,
p. 27). -/
theorem solution :
    IsPhaseFamily R185 ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ σ : Theta 195 39 → Equiv.Perm (Fin N),
      ∀ J : Matrix (HI 195 39 N 197) (Fin (1460730375 * (N - 1))) ℂ,
        Jᴴ * J = 1 → J * Jᴴ = Pmat 5 R185 σ →
          stinespring (isoTensor J (conjMat J)) (maxEnt (Fin (1460730375 * (N - 1)))) =
            rhoKT 195 (5 / 39) := by
  refine ⟨isPhaseFamily_R185, ?_⟩
  intro N hN σ J hJ1 hJ2
  have h := (theorem_3_4 195 39 5 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    R185 isPhaseFamily_R185 N hN σ).2
  have heq : 195 ^ 2 * 5 * 39 * (N - 1) * 197 = 1460730375 * (N - 1) := by ring
  rw [heq] at h
  have h5 : ((5 : ℕ) : ℝ) / ((39 : ℕ) : ℝ) = 5 / 39 := by norm_num
  rw [h5] at h
  exact h J hJ1 hJ2
