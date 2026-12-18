-- Prove2me | solution 1 for OpCharQT.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:13:30.963872+00:00
-- url     : https://prove2.me/submissions/47d78bc4-dd8e-4d5f-a9c6-88d093ed8967

import Mathlib
import Definitions.hex_0f.hex_8e.Def_OpCharQT_Qudit

set_option autoImplicit false

open OpCharQT Matrix

namespace L24

variable {d : ℕ} [NeZero d]

lemma om_prim : IsPrimitiveRoot (omegaD d) d := by
  unfold omegaD
  exact Complex.isPrimitiveRoot_exp d (NeZero.ne d)

/-- the additive character `x ↦ ω^x` -/
noncomputable def ψ (x : ZMod d) : ℂ := omegaD d ^ x.val

lemma om_pow_mod (n : ℕ) : omegaD d ^ n = omegaD d ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, (om_prim (d := d)).pow_eq_one, one_pow,
    one_mul]

lemma ψ_add (x y : ZMod d) : ψ (x + y) = ψ x * ψ y := by
  unfold ψ
  rw [ZMod.val_add, ← om_pow_mod, pow_add]

lemma ψ_zero : ψ (0 : ZMod d) = 1 := by simp [ψ]

lemma ψ_mul_neg (x : ZMod d) : ψ x * ψ (-x) = 1 := by
  rw [← ψ_add, add_neg_cancel, ψ_zero]

lemma ψ_ne_zero (x : ZMod d) : ψ x ≠ 0 := by
  intro h
  have := ψ_mul_neg x
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma om_norm : ‖omegaD d‖ = 1 := (om_prim (d := d)).norm'_eq_one (NeZero.ne d)

lemma ψ_star (x : ZMod d) : star (ψ x) = ψ (-x) := by
  have h1 : ‖ψ x‖ = 1 := by unfold ψ; rw [norm_pow, om_norm, one_pow]
  have h2 : star (ψ x) * ψ x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    rw [Complex.normSq_eq_norm_sq, h1]; norm_num
  have h3 := ψ_mul_neg x
  calc star (ψ x) = star (ψ x) * (ψ x * ψ (-x)) := by rw [h3, mul_one]
    _ = (star (ψ x) * ψ x) * ψ (-x) := by ring
    _ = ψ (-x) := by rw [h2, one_mul]

lemma ψ_natmul (x : ZMod d) (n : ℕ) : omegaD d ^ (x.val * n) = ψ (x * (n : ZMod d)) := by
  unfold ψ
  rw [ZMod.val_mul, ZMod.val_natCast, om_pow_mod (x.val * n)]
  congr 1
  exact (Nat.ModEq.mul_left _ (Nat.mod_modEq n d)).symm

/-- character sum -/
lemma sum_ψ (x : ZMod d) : ∑ p : ZMod d, ψ (p * x) = if x = 0 then (d : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp [ψ_zero]
  · -- geometric series
    set z := ψ x with hz
    have hψ : ∀ p : ZMod d, ψ (p * x) = z ^ p.val := by
      intro p
      rw [hz]
      unfold ψ
      rw [← pow_mul, ZMod.val_mul, ← om_pow_mod, mul_comm]
    have hz1 : z ≠ 1 := by
      rw [hz]; unfold ψ
      intro h
      have hv : x.val < d := ZMod.val_lt x
      have hv0 : x.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
      exact (om_prim (d := d)).pow_ne_one_of_pos_of_lt hv0 hv h
    have hzd : z ^ d = 1 := by
      rw [hz]; unfold ψ; rw [← pow_mul, mul_comm, pow_mul, (om_prim (d := d)).pow_eq_one, one_pow]
    simp_rw [hψ]
    have hsum : ∑ p : ZMod d, z ^ p.val = ∑ i ∈ Finset.range d, z ^ i := by
      refine Finset.sum_bij (fun p _ => p.val) (fun p _ => Finset.mem_range.mpr (ZMod.val_lt p))
        (fun a _ b _ h => ZMod.val_injective d h) (fun i hi => ⟨(i : ZMod d), Finset.mem_univ _, ?_⟩)
        (fun _ _ => rfl)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    rw [hsum]
    have := geom_sum_mul z d
    rw [hzd, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz1)

/-- entries of the Weyl operators -/
lemma clock_pow (n : ℕ) : clockZ d ^ n = Matrix.diagonal fun q => omegaD d ^ (q.val * n) := by
  unfold clockZ
  rw [Matrix.diagonal_pow]
  congr 1; funext q; simp [pow_mul]

lemma shift_pow (n : ℕ) (i j : ZMod d) : (shiftX d ^ n) i j = if i = j + (n : ZMod d) then 1 else 0 := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, shiftX]
    rw [Finset.sum_eq_single (j + 1)]
    · simp only [if_true, mul_one]
      congr 1
      push_cast; rw [add_assoc, add_comm 1 (n : ZMod d)]
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma weyl_apply (s : Qd d) (a b : ZMod d) :
    weyl d s a b = ψ (s.1 * a) * (if a = b + s.2 then 1 else 0) := by
  unfold weyl
  rw [clock_pow, Matrix.diagonal_mul, shift_pow, ZMod.natCast_zmod_val, ψ_natmul,
    ZMod.natCast_zmod_val, mul_comm a]


variable (ξ₁ ξ₂ : Matrix (ZMod d) (ZMod d) ℂ)

/-- Erwin's operator `M = w_μ ξ_r†` -/
noncomputable def Mop (r : Fin 3) (μ : Qd d) : Matrix (ZMod d) (ZMod d) ℂ :=
  weyl d μ * (xiD d ξ₁ ξ₂ r)ᴴ

lemma erwin_eq (r : Fin 3) (μ : Qd d) (b c : ZMod d) :
    quditErwinVec d ξ₁ ξ₂ r μ b c = Mop ξ₁ ξ₂ r μ b c * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) := by
  unfold quditErwinVec bellD
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

lemma star_bell (i j : ZMod d) : star (bellD d i j) = bellD d i j := by
  unfold bellD; split_ifs <;> simp

lemma expect_eq (r : Fin 3) (μ : Qd d) (X Y : Matrix (ZMod d) (ZMod d) ℂ) :
    quditExpect d ξ₁ ξ₂ r μ X Y = ((((Real.sqrt d)⁻¹ : ℝ) : ℂ)) ^ 6 *
      ∑ a : ZMod d, ∑ c : ZMod d, ∑ a' : ZMod d, ∑ c' : ZMod d,
        X a a' * (Mop ξ₁ ξ₂ r μ a c * star (Mop ξ₁ ξ₂ r μ a' c')) * Y c c' := by
  unfold quditExpect
  simp only [erwin_eq, star_mul', star_bell]
  simp only [bellD, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have hs : star ((((Real.sqrt d)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt d)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [hs, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ =>
    Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun c' _ => ?_))))
  ring


lemma sqrt_inv_pow6 : ((((Real.sqrt d)⁻¹ : ℝ) : ℂ)) ^ 6 = 1 / (d : ℂ) ^ 3 := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h : ((Real.sqrt d)⁻¹ : ℝ) ^ 6 = 1 / (d : ℝ) ^ 3 := by
    rw [inv_pow, show (6:ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hd]; ring
  rw [← Complex.ofReal_pow, h]
  push_cast
  ring

/-- the correlation matrix formula `C_{st} = (1/d) Σ (w_s)_{aa'} (M w_t M†)_{aa'}` -/
lemma Cq_eq (r : Fin 3) (μ : Qd d) (s t : Qd d) :
    Cq d ξ₁ ξ₂ r μ s t = (1 / (d : ℂ)) * ∑ a : ZMod d, ∑ a' : ZMod d,
      weyl d s a a' * (Mop ξ₁ ξ₂ r μ * weyl d t * (Mop ξ₁ ξ₂ r μ)ᴴ) a a' := by
  unfold Cq
  rw [expect_eq, sqrt_inv_pow6]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have key : ∀ a a', ∑ c : ZMod d, ∑ c' : ZMod d,
      weyl d s a a' * (Mop ξ₁ ξ₂ r μ a c * star (Mop ξ₁ ξ₂ r μ a' c')) * weyl d t c c' =
      weyl d s a a' * (Mop ξ₁ ξ₂ r μ * weyl d t * (Mop ξ₁ ξ₂ r μ)ᴴ) a a' := by
    intro a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  have : ∑ a : ZMod d, ∑ c : ZMod d, ∑ a' : ZMod d, ∑ c' : ZMod d,
      weyl d s a a' * (Mop ξ₁ ξ₂ r μ a c * star (Mop ξ₁ ξ₂ r μ a' c')) * weyl d t c c' =
      ∑ a : ZMod d, ∑ a' : ZMod d,
        weyl d s a a' * (Mop ξ₁ ξ₂ r μ * weyl d t * (Mop ξ₁ ξ₂ r μ)ᴴ) a a' := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a' _ => key a a')
  rw [this]
  field_simp


lemma weyl_pair (t : Qd d) (K : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ a : ZMod d, ∑ a' : ZMod d, weyl d t a a' * K a a' = ∑ a : ZMod d, ψ (t.1 * a) * K a (a - t.2) := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (a - t.2)]
  · rw [weyl_apply, if_pos (by ring)]; ring
  · intro b _ hb
    rw [weyl_apply, if_neg, mul_zero, zero_mul]
    intro h; apply hb; rw [h]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- completeness of the Weyl basis -/
lemma complete (K : Matrix (ZMod d) (ZMod d) ℂ)
    (h : ∀ t : Qd d, ∑ a : ZMod d, ∑ a' : ZMod d, weyl d t a a' * K a a' = 0) : K = 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  ext i j
  set q := i - j with hq
  have hy : ∀ p : ZMod d, ∑ a : ZMod d, ψ (p * a) * K a (a - q) = 0 := by
    intro p; rw [← weyl_pair (p, q) K]; exact h (p, q)
  -- inverse Fourier transform
  have key : (d : ℂ) * K i (i - q) = 0 := by
    have h1 : ∑ p : ZMod d, ψ (-(p * i)) * ∑ a : ZMod d, ψ (p * a) * K a (a - q) = 0 := by
      simp [hy]
    have h2 : ∑ p : ZMod d, ψ (-(p * i)) * ∑ a : ZMod d, ψ (p * a) * K a (a - q) =
        ∑ a : ZMod d, K a (a - q) * ∑ p : ZMod d, ψ (p * (a - i)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun p _ => ?_))
      have : ψ (p * (a - i)) = ψ (-(p * i)) * ψ (p * a) := by
        rw [← ψ_add]; congr 1; ring
      rw [this]; ring
    rw [h2] at h1
    simp only [sum_ψ, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    rw [mul_comm]; exact h1
  have : K i (i - q) = 0 := (mul_eq_zero.mp key).resolve_left hd
  rw [hq, sub_sub_cancel] at this
  simpa using this

lemma weyl_trace (t : Qd d) : ∑ a : ZMod d, weyl d t a a = if t = 0 then (d : ℂ) else 0 := by
  simp only [weyl_apply]
  by_cases h2 : t.2 = 0
  · have : ∀ a : ZMod d, ψ (t.1 * a) * (if a = a + t.2 then (1:ℂ) else 0) = ψ (a * t.1) := by
      intro a; rw [h2, add_zero, if_pos rfl, mul_one, mul_comm]
    rw [Finset.sum_congr rfl (fun a _ => this a), sum_ψ]
    by_cases h1 : t.1 = 0
    · rw [if_pos h1, if_pos (Prod.ext h1 h2)]
    · rw [if_neg h1, if_neg (fun h => h1 (by rw [h]; rfl))]
  · have : ∀ a : ZMod d, ψ (t.1 * a) * (if a = a + t.2 then (1:ℂ) else 0) = 0 := by
      intro a; rw [if_neg, mul_zero]; intro h; apply h2
      have := congrArg (fun x => x - a) h; simpa using this.symm
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const_zero,
      if_neg (fun h => h2 (by rw [h]; rfl))]

lemma weyl_zero : weyl d (0 : Qd d) = 1 := by
  simp [weyl]

lemma conj_weyl_apply (μ : Qd d) (Y : Matrix (ZMod d) (ZMod d) ℂ) (a a' : ZMod d) :
    (weyl d μ * Y * (weyl d μ)ᴴ) a a' = ψ (μ.1 * a) * ψ (-(μ.1 * a')) * Y (a - μ.2) (a' - μ.2) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (a' - μ.2)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (a - μ.2)]
    · rw [Matrix.conjTranspose_apply, weyl_apply, weyl_apply, if_pos (by ring), if_pos (by ring),
        star_mul', ψ_star]
      simp; ring
    · intro b _ hb
      rw [weyl_apply, if_neg, mul_zero, zero_mul]
      intro h; apply hb; rw [h]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, weyl_apply, if_neg, mul_zero, star_zero, mul_zero]
    intro h; apply hb; rw [h]; ring
  · intro h; exact absurd (Finset.mem_univ _) h


lemma Mop_zero (r : Fin 3) : Mop ξ₁ ξ₂ r 0 = (xiD d ξ₁ ξ₂ r)ᴴ := by
  simp [Mop, weyl_zero]

lemma Mop_mu (r : Fin 3) (μ : Qd d) : Mop ξ₁ ξ₂ r μ = weyl d μ * Mop ξ₁ ξ₂ r 0 := by
  rw [Mop_zero]; rfl

lemma Cq00 (t : Qd d) : Cq d ξ₁ ξ₂ 0 0 0 t = if t = 0 then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [Cq_eq, Mop_zero]
  have hx : xiD d ξ₁ ξ₂ 0 = 1 := rfl
  simp only [hx, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, weyl_zero]
  have : ∀ a : ZMod d, ∑ a' : ZMod d, (1 : Matrix (ZMod d) (ZMod d) ℂ) a a' * weyl d t a a' =
      weyl d t a a := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun a _ => this a), weyl_trace]
  split_ifs
  · field_simp
  · simp

/-- row characters: `C^{(r)}_μ = K^L_μ C^{(r)}_0` -/
lemma Cq_mu (r : Fin 3) (μ s t : Qd d) :
    Cq d ξ₁ ξ₂ r μ s t = KL d μ s s * Cq d ξ₁ ξ₂ r 0 s t := by
  rw [Cq_eq, Cq_eq]
  set Y := Mop ξ₁ ξ₂ r 0 * weyl d t * (Mop ξ₁ ξ₂ r 0)ᴴ with hY
  have hconj : Mop ξ₁ ξ₂ r μ * weyl d t * (Mop ξ₁ ξ₂ r μ)ᴴ = weyl d μ * Y * (weyl d μ)ᴴ := by
    rw [hY, Mop_mu, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, weyl_pair, weyl_pair]
  have hKL : KL d μ s s = ψ (μ.1 * s.2 + μ.2 * s.1) := by
    simp [KL, Matrix.diagonal_apply_eq, ψ]
  rw [hKL]
  have hre := Equiv.sum_comp (Equiv.addRight μ.2)
    (fun a => ψ (s.1 * a) * (weyl d μ * Y * (weyl d μ)ᴴ) a (a - s.2))
  rw [← hre]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Equiv.coe_addRight]
  rw [conj_weyl_apply]
  have e1 : b + μ.2 - μ.2 = b := by ring
  have e2 : b + μ.2 - s.2 - μ.2 = b - s.2 := by ring
  rw [e1, e2]
  have hph : ψ (s.1 * (b + μ.2)) * (ψ (μ.1 * (b + μ.2)) * ψ (-(μ.1 * (b + μ.2 - s.2)))) =
      ψ (μ.1 * s.2 + μ.2 * s.1) * ψ (s.1 * b) := by
    rw [← ψ_add, ← ψ_add, ← ψ_add]; congr 1; ring
  calc (1 / (d : ℂ)) * (ψ (s.1 * (b + μ.2)) * (ψ (μ.1 * (b + μ.2)) * ψ (-(μ.1 * (b + μ.2 - s.2))) *
        Y b (b - s.2)))
      = (1 / (d : ℂ)) * ((ψ (s.1 * (b + μ.2)) * (ψ (μ.1 * (b + μ.2)) *
          ψ (-(μ.1 * (b + μ.2 - s.2))))) * Y b (b - s.2)) := by ring
    _ = _ := by rw [hph]; ring

lemma pairing_eq_trace (A M : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ a : ZMod d, ∑ a' : ZMod d, A a a' * M a a' = (Aᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- a general rearrangement of the pairing -/
lemma pair_conj (A B C X : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ a : ZMod d, ∑ a' : ZMod d, A a a' * (B * X * C) a a' =
      ∑ a : ZMod d, ∑ a' : ZMod d, (Bᵀ * A * Cᵀ) a a' * X a a' := by
  rw [pairing_eq_trace, pairing_eq_trace]
  have h1 : (Bᵀ * A * Cᵀ)ᵀ = C * Aᵀ * B := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1]
  rw [show Aᵀ * (B * X * C) = (Aᵀ * B * X) * C by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma weyl_normsq (s : Qd d) :
    ∑ a : ZMod d, ∑ a' : ZMod d, weyl d s a a' * star (weyl d s a a') = (d : ℂ) := by
  have : ∀ a : ZMod d, ∑ a' : ZMod d, weyl d s a a' * star (weyl d s a a') = 1 := by
    intro a
    rw [Finset.sum_eq_single (a - s.2)]
    · rw [weyl_apply, if_pos (by ring), mul_one, ψ_star, ψ_mul_neg]
    · intro b _ hb
      rw [weyl_apply, if_neg, mul_zero, zero_mul]
      intro h; apply hb; rw [h]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun a _ => this a)]
  simp

lemma weyl_ne_zero (t : Qd d) : weyl d t ≠ 0 := by
  intro h
  have := congrFun (congrFun h (0 + t.2)) 0
  rw [weyl_apply, if_pos rfl, mul_one] at this
  exact ψ_ne_zero _ this

lemma KL_ne_zero (μ s : Qd d) : KL d μ s s ≠ 0 := by
  have : KL d μ s s = ψ (μ.1 * s.2 + μ.2 * s.1) := by simp [KL, Matrix.diagonal_apply_eq, ψ]
  rw [this]; exact ψ_ne_zero _

section Unitary

variable (r : Fin 3) (hu1 : (xiD d ξ₁ ξ₂ r)ᴴ * xiD d ξ₁ ξ₂ r = 1)
  (hu2 : xiD d ξ₁ ξ₂ r * (xiD d ξ₁ ξ₂ r)ᴴ = 1)

include hu2 in
/-- every column of `C^{(r)}_μ` is nonzero -/
lemma col_ne (μ t : Qd d) : ∃ s : Qd d, Cq d ξ₁ ξ₂ r μ s t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h0 : ∀ s, Cq d ξ₁ ξ₂ r 0 s t = 0 := by
    intro s
    have := hcon s
    rw [Cq_mu] at this
    exact (mul_eq_zero.mp this).resolve_left (KL_ne_zero μ s)
  set ξ := xiD d ξ₁ ξ₂ r with hξ
  set Y := Mop ξ₁ ξ₂ r 0 * weyl d t * (Mop ξ₁ ξ₂ r 0)ᴴ with hY
  have hY0 : Y = 0 := by
    apply complete
    intro s
    have := h0 s
    rw [Cq_eq] at this
    exact (mul_eq_zero.mp this).resolve_left (by simp [hd])
  have hw : weyl d t = ξ * Y * ξᴴ := by
    rw [hY, Mop_zero, Matrix.conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [hu2, Matrix.one_mul, Matrix.mul_assoc, hu2, Matrix.mul_one]
  rw [hY0, Matrix.mul_zero, Matrix.zero_mul] at hw
  exact weyl_ne_zero t hw

include hu1 in
lemma Cq_r0_s0 (s : Qd d) (hs : s ≠ 0) : Cq d ξ₁ ξ₂ r 0 s 0 = 0 := by
  rw [Cq_eq, Mop_zero, weyl_zero, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hu1]
  have : ∀ a : ZMod d, ∑ a' : ZMod d, weyl d s a a' * (1 : Matrix (ZMod d) (ZMod d) ℂ) a a' =
      weyl d s a a := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [Matrix.one_apply_ne (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun a _ => this a), weyl_trace, if_neg hs, mul_zero]

include hu1 in
/-- every nonzero row of `C^{(r)}_0` has a nonzero entry off the unit column -/
lemma row_ne (s : Qd d) (hs : s ≠ 0) : ∃ t : Qd d, t ≠ 0 ∧ Cq d ξ₁ ξ₂ r 0 s t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hall : ∀ t, Cq d ξ₁ ξ₂ r 0 s t = 0 := by
    intro t
    by_cases ht : t = 0
    · rw [ht]; exact Cq_r0_s0 ξ₁ ξ₂ r hu1 s hs
    · exact hcon t ht
  set ξ := xiD d ξ₁ ξ₂ r with hξ
  set K := (ξᴴ)ᵀ * weyl d s * ξᵀ with hK
  have hpair : ∀ X : Matrix (ZMod d) (ZMod d) ℂ,
      ∑ a : ZMod d, ∑ a' : ZMod d, weyl d s a a' * (ξᴴ * X * ξ) a a' =
        ∑ a : ZMod d, ∑ a' : ZMod d, K a a' * X a a' := fun X => pair_conj _ _ _ _
  have hK0 : K = 0 := by
    apply complete
    intro t
    have := hall t
    rw [Cq_eq, Mop_zero, Matrix.conjTranspose_conjTranspose, hpair] at this
    have h2 := (mul_eq_zero.mp this).resolve_left (by simp [hd])
    rw [← h2]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    ring
  set C : Matrix (ZMod d) (ZMod d) ℂ := Matrix.of fun a a' => star (weyl d s a a') with hC
  have h1 := hpair (ξ * C * ξᴴ)
  have e : ξᴴ * (ξ * C * ξᴴ) * ξ = C := by
    simp only [← Matrix.mul_assoc]
    rw [hu1, Matrix.one_mul, Matrix.mul_assoc, hu1, Matrix.mul_one]
  rw [e, hK0] at h1
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, hC, Matrix.of_apply] at h1
  rw [weyl_normsq] at h1
  exact hd h1

end Unitary


/-- uniformity from vanishing nontrivial character sums -/
lemma uniform (B : Qd d → Qd d → ZMod d) (hB : ∀ μ ν s, B (μ - ν) s = B μ s - B ν s)
    (hB0 : ∀ μ, B μ 0 = 0) (horth : ∀ x, ∑ s, ψ (B x s) = if x = 0 then (d : ℂ) ^ 2 else 0)
    (p : Qd d → ℝ) (P : ℝ) (htot : ∑ μ, p μ = P)
    (hchar : ∀ s, s ≠ 0 → ∑ μ, (p μ : ℂ) * ψ (B μ s) = 0) (ν : Qd d) :
    p ν = P / (d : ℝ) ^ 2 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hS1 : ∑ s, ψ (-(B ν s)) * ∑ μ, (p μ : ℂ) * ψ (B μ s) = (P : ℂ) := by
    rw [Finset.sum_eq_single (0 : Qd d)]
    · simp only [hB0, neg_zero, ψ_zero, mul_one, one_mul]
      exact_mod_cast htot
    · intro s _ hs; rw [hchar s hs, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS2 : ∑ s, ψ (-(B ν s)) * ∑ μ, (p μ : ℂ) * ψ (B μ s) = (d : ℂ) ^ 2 * (p ν : ℂ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ μ, ∑ s, ψ (-(B ν s)) * ((p μ : ℂ) * ψ (B μ s)) =
        (p μ : ℂ) * ∑ s, ψ (B (μ - ν) s) := by
      intro μ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hB, sub_eq_add_neg, ψ_add]; ring
    rw [Finset.sum_congr rfl (fun μ _ => this μ)]
    simp only [horth, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hS2] at hS1
  have : ((d : ℝ) ^ 2 * p ν : ℝ) = P := by exact_mod_cast hS1
  field_simp
  linarith

lemma orth_L (x : Qd d) :
    ∑ s : Qd d, ψ (x.1 * s.2 + x.2 * s.1) = if x = 0 then (d : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have : ∀ a b : ZMod d, ψ (x.1 * b + x.2 * a) = ψ (a * x.2) * ψ (b * x.1) := by
    intro a b; rw [← ψ_add]; congr 1; ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_ψ]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0
  · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2)]; ring
  · rw [if_neg h2, zero_mul, if_neg (fun h => h2 (by rw [h]; rfl))]
  · rw [if_neg h1, mul_zero, if_neg (fun h => h1 (by rw [h]; rfl))]
  · rw [if_neg h1, mul_zero, if_neg (fun h => h1 (by rw [h]; rfl))]

lemma orth_R (x : Qd d) :
    ∑ s : Qd d, ψ (x.1 * s.2 - x.2 * s.1) = if x = 0 then (d : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have : ∀ a b : ZMod d, ψ (x.1 * b - x.2 * a) = ψ (a * (-x.2)) * ψ (b * x.1) := by
    intro a b; rw [← ψ_add]; congr 1; ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_ψ]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0
  · rw [if_pos h1, if_pos (by rw [h2, neg_zero]), if_pos (Prod.ext h1 h2)]; ring
  · rw [if_neg (by rwa [neg_eq_zero]), zero_mul, if_neg (fun h => h2 (by rw [h]; rfl))]
  · rw [if_neg h1, mul_zero, if_neg (fun h => h1 (by rw [h]; rfl))]
  · rw [if_neg h1, mul_zero, if_neg (fun h => h1 (by rw [h]; rfl))]

lemma KL_apply (μ s : Qd d) : KL d μ s s = ψ (μ.1 * s.2 + μ.2 * s.1) := by
  simp [KL, Matrix.diagonal_apply_eq, ψ]

lemma KR_apply (μ s : Qd d) : KR d μ s s = ψ (μ.1 * s.2 - μ.2 * s.1) := by
  simp [KR, Matrix.diagonal_apply_eq, ψ]

lemma KR_add (a b t : Qd d) : KR d (a + b) t t = KR d a t t * KR d b t t := by
  rw [KR_apply, KR_apply, KR_apply, ← ψ_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma KL_zero (s : Qd d) : KL d 0 s s = 1 := by rw [KL_apply]; simp [ψ_zero]

lemma KR_zero (s : Qd d) : KR d 0 s s = 1 := by rw [KR_apply]; simp [ψ_zero]

lemma KR_ne_zero (μ s : Qd d) : KR d μ s s ≠ 0 := by rw [KR_apply]; exact ψ_ne_zero _

lemma triple_apply (a b : Qd d) (C : Matrix (Qd d) (Qd d) ℂ) (s t : Qd d) :
    (KL d a * C * KR d b) s t = KL d a s s * C s t * KR d b t t := by
  unfold KL KR
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Matrix.diagonal_apply_eq]


section GPT

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (I : QInstance d VA W)

lemma chain_append (L : List (Fin 3 × Qd d)) (y : Fin 3 × Qd d) :
    I.chain (L ++ [y]) = I.ρ.comp (I.φ y.1 y.2) * I.chain L := by
  induction L with
  | nil => simp [QInstance.chain]
  | cons x L ih =>
    simp only [List.cons_append, QInstance.chain, ih, mul_assoc]

lemma corr_sum {ι : Type*} [Fintype ι] (L : ι → (VA →L[ℝ] W)) (s t : Qd d) :
    I.corr (∑ i, L i) s t = ∑ i, I.corr (L i) s t := by
  unfold QInstance.corr
  simp only [ContinuousLinearMap.sum_apply, map_sum, Complex.ofReal_sum]
  split_ifs with hs ht ht
  · rfl
  · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  · simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact Finset.sum_comm

lemma sum_last (hmeas : I.MeasCond) (L : List (Fin 3 × Qd d)) (r' : Fin 3) (s t : Qd d) :
    ∑ μ' : Qd d, I.corr ((I.chain (L ++ [(r', μ')])).comp I.ρ) s t =
      I.corr ((I.chain L).comp I.ρ) s 0 * I.corr I.ρ 0 t := by
  rw [← corr_sum]
  have hR : ∑ μ' : Qd d, (I.chain (L ++ [(r', μ')])).comp I.ρ =
      (I.oneB.comp ((I.chain L).comp I.ρ)).smulRight (I.ρ I.oneA) := by
    ext x
    simp only [chain_append, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.smulRight_apply]
    rw [← map_sum]
    have e : ∑ μ' : Qd d, (I.φ r' μ') (I.chain L (I.ρ x)) = I.oneB (I.chain L (I.ρ x)) • I.oneA := by
      rw [← ContinuousLinearMap.sum_apply, hmeas r', ContinuousLinearMap.smulRight_apply]
    rw [e, map_smul]
  rw [hR]
  unfold QInstance.corr
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_smul,
    smul_eq_mul, Complex.ofReal_mul, if_true]
  split_ifs with hs ht ht
  · ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_); ring
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring

lemma corr00 (M : VA →L[ℝ] W) : I.corr M 0 0 = ((I.oneB (M I.oneA) : ℝ) : ℂ) := by
  simp [QInstance.corr]

/-- the generic step -/
lemma step (hmeas : I.MeasCond) (hT0 : ∀ t : Qd d, I.corr I.ρ 0 t = if t = 0 then 1 else 0)
    (L : List (Fin 3 × Qd d)) (r' : Fin 3)
    (B : Qd d → Qd d → ZMod d) (hB : ∀ μ ν s, B (μ - ν) s = B μ s - B ν s)
    (hB0 : ∀ μ, B μ 0 = 0) (horth : ∀ x, ∑ s, ψ (B x s) = if x = 0 then (d : ℂ) ^ 2 else 0)
    (hcond : ∀ k : Qd d, k ≠ 0 → ∃ s t : Qd d, t ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ μ' : Qd d,
      I.corr ((I.chain (L ++ [(r', μ')])).comp I.ρ) s t =
        (I.prob (L ++ [(r', μ')]) : ℂ) * (c * ψ (B μ' k))) :
    ∀ μ', I.prob (L ++ [(r', μ')]) = I.prob L / (d : ℝ) ^ 2 := by
  have htot : ∑ μ', I.prob (L ++ [(r', μ')]) = I.prob L := by
    have h := sum_last I hmeas L r' 0 0
    rw [hT0, if_pos rfl, mul_one] at h
    simp only [corr00, ContinuousLinearMap.comp_apply] at h
    have h' : ((∑ μ', I.prob (L ++ [(r', μ')]) : ℝ) : ℂ) = ((I.prob L : ℝ) : ℂ) := by
      push_cast; exact h
    exact_mod_cast h'
  have hchar : ∀ k, k ≠ 0 → ∑ μ', (I.prob (L ++ [(r', μ')]) : ℂ) * ψ (B μ' k) = 0 := by
    intro k hk
    obtain ⟨s, t, ht, c, hc, hμ⟩ := hcond k hk
    have h := sum_last I hmeas L r' s t
    rw [hT0, if_neg ht, mul_zero] at h
    simp only [hμ] at h
    have h2 : c * ∑ μ', (I.prob (L ++ [(r', μ')]) : ℂ) * ψ (B μ' k) = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl (fun μ' _ => ?_)
      ring
    exact (mul_eq_zero.mp h2).resolve_left hc
  intro μ'
  exact uniform B hB hB0 horth (fun μ' => I.prob (L ++ [(r', μ')])) (I.prob L) htot hchar μ'

end GPT


section Main

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (I : QInstance d VA W)

lemma BL_sub (μ ν s : Qd d) : (μ - ν).1 * s.2 + (μ - ν).2 * s.1 =
    (μ.1 * s.2 + μ.2 * s.1) - (ν.1 * s.2 + ν.2 * s.1) := by
  simp only [Prod.fst_sub, Prod.snd_sub]; ring

lemma BR_sub (μ ν s : Qd d) : (μ - ν).1 * s.2 - (μ - ν).2 * s.1 =
    (μ.1 * s.2 - μ.2 * s.1) - (ν.1 * s.2 - ν.2 * s.1) := by
  simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- the last Erwin is the special one (or a zero setting at the end): row characters -/
lemma prob_special (hmeas : I.MeasCond) (hC : I.Condition1 ξ₁ ξ₂)
    (r : Fin 3) (hu1 : (xiD d ξ₁ ξ₂ r)ᴴ * xiD d ξ₁ ξ₂ r = 1) (m₁ : List (Qd d)) (μ' : Qd d) :
    I.prob (QInstance.zp m₁ r μ' []) =
      I.prob (m₁.map (fun a => ((0 : Fin 3), a))) / (d : ℝ) ^ 2 := by
  have hz : ∀ μ', QInstance.zp m₁ r μ' [] = m₁.map (fun a => ((0 : Fin 3), a)) ++ [(r, μ')] := by
    intro μ'; simp [QInstance.zp]
  have hT0 : ∀ t : Qd d, I.corr I.ρ 0 t = if t = 0 then 1 else 0 := by
    intro t; rw [hC.1, Cq00]
  rw [hz]
  refine step I hmeas hT0 _ r (fun μ s => μ.1 * s.2 + μ.2 * s.1) BL_sub
    (fun μ => by simp) orth_L ?_ μ'
  intro k hk
  obtain ⟨t, ht, hCt⟩ := row_ne ξ₁ ξ₂ r hu1 k hk
  refine ⟨k, t, ht, KL d m₁.sum k k * Cq d ξ₁ ξ₂ r 0 k t,
    mul_ne_zero (KL_ne_zero _ _) hCt, ?_⟩
  intro μ''
  have h := hC.2 m₁ r μ'' [] k t
  rw [hz] at h
  rw [h, triple_apply, Cq_mu, KL_apply μ'', List.sum_nil, KR_zero]
  ring

lemma prob_zeros (hmeas : I.MeasCond) (hC : I.Condition1 ξ₁ ξ₂) (m : List (Qd d)) :
    I.prob (m.map (fun a => ((0 : Fin 3), a))) = (1 / (d : ℝ) ^ 2) ^ m.length := by
  induction m using List.reverseRecOn with
  | nil =>
    have h := hC.1 0 0
    rw [Cq00, if_pos rfl, corr00] at h
    simp only [List.map_nil, List.length_nil, pow_zero]
    unfold QInstance.prob
    simp only [QInstance.chain, ContinuousLinearMap.one_apply]
    exact_mod_cast h
  | append_singleton m a ih =>
    have hz : (m ++ [a]).map (fun a => ((0 : Fin 3), a)) = QInstance.zp m 0 a [] := by
      simp [QInstance.zp]
    have hu1 : (xiD d ξ₁ ξ₂ 0)ᴴ * xiD d ξ₁ ξ₂ 0 = 1 := by
      show (1 : Matrix (ZMod d) (ZMod d) ℂ)ᴴ * 1 = 1
      simp
    rw [hz, prob_special ξ₁ ξ₂ I hmeas hC 0 hu1 m a, ih, List.length_append, List.length_singleton,
      pow_succ]
    ring

end Main

end L24

theorem solution (d : ℕ) [NeZero d] {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ξ₁ ξ₂ : Matrix.unitaryGroup (ZMod d) ℂ) (I : QInstance d VA W) (hmeas : I.MeasCond)
    (hC : I.Condition1 (ξ₁ : Matrix (ZMod d) (ZMod d) ℂ) (ξ₂ : Matrix (ZMod d) (ZMod d) ℂ))
    (m₁ : List (Qd d)) (r : Fin 3) (μ : Qd d) (m₂ : List (Qd d)) :
    I.prob (QInstance.zp m₁ r μ m₂) = (1 / (d : ℝ) ^ 2) ^ (QInstance.zp m₁ r μ m₂).length := by
  set x₁ : Matrix (ZMod d) (ZMod d) ℂ := (ξ₁ : Matrix (ZMod d) (ZMod d) ℂ) with hx₁
  set x₂ : Matrix (ZMod d) (ZMod d) ℂ := (ξ₂ : Matrix (ZMod d) (ZMod d) ℂ) with hx₂
  have hu : ∀ r : Fin 3, (xiD d x₁ x₂ r)ᴴ * xiD d x₁ x₂ r = 1 ∧ xiD d x₁ x₂ r * (xiD d x₁ x₂ r)ᴴ = 1 := by
    intro r
    have h1 : x₁ᴴ * x₁ = 1 ∧ x₁ * x₁ᴴ = 1 := by
      refine ⟨?_, ?_⟩
      · have := Matrix.mem_unitaryGroup_iff'.mp ξ₁.2; simpa [Matrix.star_eq_conjTranspose] using this
      · have := Matrix.mem_unitaryGroup_iff.mp ξ₁.2; simpa [Matrix.star_eq_conjTranspose] using this
    have h2 : x₂ᴴ * x₂ = 1 ∧ x₂ * x₂ᴴ = 1 := by
      refine ⟨?_, ?_⟩
      · have := Matrix.mem_unitaryGroup_iff'.mp ξ₂.2; simpa [Matrix.star_eq_conjTranspose] using this
      · have := Matrix.mem_unitaryGroup_iff.mp ξ₂.2; simpa [Matrix.star_eq_conjTranspose] using this
    fin_cases r
    · show (1 : Matrix (ZMod d) (ZMod d) ℂ)ᴴ * 1 = 1 ∧ 1 * (1 : Matrix (ZMod d) (ZMod d) ℂ)ᴴ = 1
      simp
    · exact h1
    · exact h2
  have hT0 : ∀ t : Qd d, I.corr I.ρ 0 t = if t = 0 then 1 else 0 := by
    intro t; rw [hC.1, L24.Cq00]
  have hlen : (QInstance.zp m₁ r μ m₂).length = m₁.length + 1 + m₂.length := by
    simp [QInstance.zp]; omega
  rw [hlen]
  clear hlen
  induction m₂ using List.reverseRecOn with
  | nil =>
    rw [L24.prob_special x₁ x₂ I hmeas hC r (hu r).1 m₁ μ, L24.prob_zeros x₁ x₂ I hmeas hC m₁]
    simp only [List.length_nil, add_zero, pow_succ]
    ring
  | append_singleton m₂ a ih =>
    have hz : ∀ μ' : Qd d, QInstance.zp m₁ r μ (m₂ ++ [μ']) = QInstance.zp m₁ r μ m₂ ++ [(0, μ')] := by
      intro μ'; simp [QInstance.zp]
    have hstep := L24.step I hmeas hT0 (QInstance.zp m₁ r μ m₂) 0
      (fun μ t => μ.1 * t.2 - μ.2 * t.1) L24.BR_sub (fun μ => by simp) L24.orth_R (by
        intro k hk
        obtain ⟨s, hCs⟩ := L24.col_ne x₁ x₂ r (hu r).2 μ k
        refine ⟨s, k, hk, KL d m₁.sum s s * Cq d x₁ x₂ r μ s k * KR d m₂.sum k k,
          mul_ne_zero (mul_ne_zero (L24.KL_ne_zero _ _) hCs) (L24.KR_ne_zero _ _), ?_⟩
        intro μ'
        have h := hC.2 m₁ r μ (m₂ ++ [μ']) s k
        rw [hz] at h
        rw [h, L24.triple_apply, List.sum_append, List.sum_singleton, L24.KR_add, L24.KR_apply μ']
        ring) a
    rw [hz, hstep, ih, List.length_append, List.length_singleton,
      show m₁.length + 1 + (m₂.length + 1) = (m₁.length + 1 + m₂.length) + 1 by ring, pow_succ]
    ring
