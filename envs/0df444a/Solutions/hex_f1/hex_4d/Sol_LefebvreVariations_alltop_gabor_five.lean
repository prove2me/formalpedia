-- Prove2me | solution 1 for LefebvreVariations.alltop_gabor_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:09:51.540457+00:00
-- url     : https://prove2.me/submissions/2c6dbdc5-eccf-4290-aa24-fbd6c181dd19

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

/-! Proof outline. With ψ the standard additive character of `ZMod 5` and `c₀ = 5^{-1/2}`,
`f_n = c₀ ψ(n³)`, the block atom is `c₀ ψ((p + k)³ + p j)` and the Gabor atom `i = 5b + a` is
`c₀ ψ(p a + (p - b)³)`. Every inner product is `5⁻¹ ψ(e) ∑ₓ ψ(c x² + d x)`; its modulus is `1`
if `c = d = 0`, `0` if `c = 0 ≠ d` (character sum) and `1/√5` if `c ≠ 0` (Gauss sum). -/

open CompressedSensingRadar ComplexConjugate Finset

namespace AlltopGabor

open Fin.NatCast

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
lemma sum_lin (b : ZMod 5) : ∑ x : ZMod 5, ψ (b * x) = if b = 0 then (5 : ℂ) else 0 := by
  simp_rw [mul_comm b]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 5), ZMod.card]
  split_ifs <;> simp

lemma conj_psi (x : ZMod 5) : conj (ψ x) = ψ (-x) := (AddChar.map_neg_eq_conj _ _).symm

lemma gauss_mul_conj (c d : ZMod 5) (hc : c ≠ 0) :
    (∑ x, ψ (c * x ^ 2 + d * x)) * conj (∑ x, ψ (c * x ^ 2 + d * x)) = 5 := by
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have key : ∀ y : ZMod 5, ∑ x, ψ (c * x ^ 2 + d * x) * conj (ψ (c * y ^ 2 + d * y)) =
      ∑ t, ψ (c * t ^ 2 + d * t) * ψ ((2 * c * t) * y) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Equiv.coe_addRight]
    ring
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lin]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    rw [if_neg (mul_ne_zero (mul_ne_zero h2 hc) ht), mul_zero]
  · simp

lemma gauss_norm (c d : ZMod 5) (hc : c ≠ 0) : ‖∑ x, ψ (c * x ^ 2 + d * x)‖ ^ 2 = 5 := by
  have h := gauss_mul_conj c d hc
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

def toZ (p : Fin 5) : ZMod 5 := ((p : ℕ) : ZMod 5)

def eZ : Fin 5 ≃ ZMod 5 where
  toFun := toZ
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv p := by
    ext
    simp [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt p.isLt]
  right_inv x := by simp [toZ]

lemma toZ_sub : ∀ p q : Fin 5, toZ (p - q) = toZ p - toZ q := by decide

lemma toZ_natCast (b : ℕ) : toZ (b : Fin 5) = (b : ZMod 5) := by
  rw [toZ, Fin.val_natCast, ZMod.natCast_mod]

lemma psi_natCast (k : ℕ) : ψ (k : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * k / 5) := by
  have := ZMod.stdAddChar_coe (N := 5) (k : ℤ)
  push_cast at this
  exact this

lemma omega_pow (k : ℕ) : omega 5 ^ k = ψ (k : ZMod 5) := by
  rw [psi_natCast, omega, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def c0 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)⁻¹

lemma alltop_eq (n : Fin 5) : alltop 5 n = c0 * ψ (toZ n ^ 3) := by
  rw [alltop, show toZ n ^ 3 = (((n : ℕ) ^ 3 : ℕ) : ZMod 5) by simp [toZ], psi_natCast, c0]
  push_cast
  ring_nf

lemma c0_sq : conj c0 * c0 = (5 : ℂ)⁻¹ := by
  rw [c0, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

lemma shift_cond : ∀ p q : Fin 5, ((p : ℕ) = ((q : ℕ) + 1) % 5) ↔ q = p - 1 := by decide

lemma shift_mulVec (v : Fin 5 → ℂ) : (shiftMat 5).mulVec v = fun p => v (p - 1) := by
  funext p
  simp only [shiftMat, Matrix.mulVec, dotProduct, shift_cond, ite_mul, one_mul, zero_mul]
  simp

lemma shiftPow_mulVec (b : ℕ) (v : Fin 5 → ℂ) :
    (shiftMat 5 ^ b).mulVec v = fun p => v (p - b) := by
  induction b generalizing v with
  | zero => funext p; simp
  | succ b ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, shift_mulVec, ih]
    funext p
    congr 1
    push_cast
    rw [sub_sub, add_comm]

def A (i : Fin (5 ^ 2)) : ZMod 5 := (((i : ℕ) % 5 : ℕ) : ZMod 5)
def B (i : Fin (5 ^ 2)) : ZMod 5 := (((i : ℕ) / 5 : ℕ) : ZMod 5)

lemma atom_eq (i : Fin (5 ^ 2)) (p : Fin 5) :
    atom (gaborDict 5 (alltop 5)) i p = c0 * ψ (toZ p * A i + (toZ p - B i) ^ 3) := by
  simp only [atom, gaborDict, tfShift, modMat, Matrix.diagonal_pow, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, shiftPow_mulVec, alltop_eq, Pi.pow_apply, toZ_sub, toZ_natCast]
  rw [← pow_mul, omega_pow, mul_left_comm, ← AddChar.map_add_eq_mul]
  congr 2
  simp [toZ, A, B]

lemma AB_inj : ∀ i j : Fin (5 ^ 2), A i = A j → B i = B j → i = j := by decide

def G (Φ : Matrix (Fin 5) (Fin (5 ^ 2)) ℂ) (i j : Fin (5 ^ 2)) : ℂ :=
  ip (atom Φ i) (atom Φ j)

lemma gram (i j : Fin (5 ^ 2)) :
    G (gaborDict 5 (alltop 5)) i j = (5 : ℂ)⁻¹ * ψ (B i ^ 3 - B j ^ 3) *
      ∑ x, ψ (3 * (B i - B j) * x ^ 2 + (3 * (B j ^ 2 - B i ^ 2) + A j - A i) * x) := by
  rw [G, ip, mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp eZ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [atom_eq, atom_eq, star_mul', mul_mul_mul_comm, RCLike.star_def, c0_sq,
    conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [eZ, Equiv.coe_fn_mk]
  ring

lemma toZ_add : ∀ p q : Fin 5, toZ (p + q) = toZ p + toZ q := by decide

lemma toZ_inj : ∀ p q : Fin 5, toZ p = toZ q ↔ p = q := by decide

lemma block_eq (k j p : Fin 5) :
    blockAtom 5 (alltop 5) k j p = c0 * ψ ((toZ p + toZ k) ^ 3 + toZ p * toZ j) := by
  rw [blockAtom, alltop_eq, toZ_add, omega_pow, mul_assoc, ← AddChar.map_add_eq_mul]
  congr 3
  simp [toZ]

lemma block_ip (k k' j j' : Fin 5) :
    ip (blockAtom 5 (alltop 5) k j) (blockAtom 5 (alltop 5) k' j') =
      (5 : ℂ)⁻¹ * ψ (toZ k' ^ 3 - toZ k ^ 3) *
        ∑ x, ψ (3 * (toZ k' - toZ k) * x ^ 2 +
          (3 * (toZ k' ^ 2 - toZ k ^ 2) + toZ j' - toZ j) * x) := by
  rw [ip, mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp eZ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [block_eq, block_eq, star_mul', mul_mul_mul_comm, RCLike.star_def, c0_sq,
    conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [eZ, Equiv.coe_fn_mk]
  ring

lemma norm_quad (e c d : ZMod 5) :
    ‖(5 : ℂ)⁻¹ * ψ e * ∑ x, ψ (c * x ^ 2 + d * x)‖ =
      if c = 0 then (if d = 0 then 1 else 0) else 1 / Real.sqrt 5 := by
  rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one]
  split_ifs with hc hd
  · subst hc hd
    simp
  · subst hc
    simp only [zero_mul, zero_add]
    rw [sum_lin, if_neg hd]
    simp
  · have h5 := gauss_norm c d hc
    have hs : ‖∑ x, ψ (c * x ^ 2 + d * x)‖ = Real.sqrt 5 := by
      rw [← h5, Real.sqrt_sq (norm_nonneg _)]
    rw [hs]
    field_simp
    simp

lemma gram_le (i j : Fin (5 ^ 2)) (hij : i ≠ j) :
    ‖ip (atom (gaborDict 5 (alltop 5)) i) (atom (gaborDict 5 (alltop 5)) j)‖ ≤ 1 / Real.sqrt 5 := by
  rw [← G, gram, norm_quad]
  split_ifs with hc hd
  · exfalso
    have hB : B i = B j := by
      have : B i - B j = 0 := by
        rcases mul_eq_zero.mp hc with h | h
        · exact absurd h (by decide)
        · exact h
      exact sub_eq_zero.mp this
    rw [hB] at hd
    simp only [sub_self, mul_zero, zero_add] at hd
    exact hij (AB_inj i j (sub_eq_zero.mp hd).symm hB)
  · positivity
  · exact le_rfl

lemma gram_05 :
    ‖ip (atom (gaborDict 5 (alltop 5)) 0) (atom (gaborDict 5 (alltop 5)) 5)‖ = 1 / Real.sqrt 5 := by
  rw [← G, gram, norm_quad, if_neg (by decide)]

lemma norm2_alltop : norm2 (alltop 5) = 1 := by
  have h : ∀ n, ‖alltop 5 n‖ ^ 2 = 1 / 5 := fun n => by
    rw [alltop_eq, norm_mul, AddChar.norm_apply, mul_one, c0, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold norm2
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end AlltopGabor

open CompressedSensingRadar in
theorem solution :
    norm2 (alltop 5) = 1 ∧
    (∀ k j j' : Fin 5,
      ‖ip (blockAtom 5 (alltop 5) k j) (blockAtom 5 (alltop 5) k j')‖ = if j = j' then 1 else 0) ∧
    (∀ k k' : Fin 5, k ≠ k' → ∀ j j' : Fin 5,
      ‖ip (blockAtom 5 (alltop 5) k j) (blockAtom 5 (alltop 5) k' j')‖ = 1 / Real.sqrt 5) ∧
    coherence (gaborDict 5 (alltop 5)) = 1 / Real.sqrt 5 := by
  refine ⟨AlltopGabor.norm2_alltop, fun k j j' => ?_, fun k k' hk j j' => ?_, ?_⟩
  · rw [AlltopGabor.block_ip, AlltopGabor.norm_quad, if_pos (by ring)]
    simp only [sub_self, mul_zero, zero_add, sub_eq_zero, AlltopGabor.toZ_inj, eq_comm]
  · rw [AlltopGabor.block_ip, AlltopGabor.norm_quad, if_neg]
    exact mul_ne_zero (by decide)
      (sub_ne_zero.mpr fun h => hk ((AlltopGabor.toZ_inj _ _).mp h).symm)
  · have h0 : (0 : ℝ) ≤ 1 / Real.sqrt 5 := by positivity
    unfold coherence
    apply le_antisymm
    · exact Real.iSup_le (fun i => Real.iSup_le (fun j => Real.iSup_le
        (fun hij => AlltopGabor.gram_le i j hij) h0) h0) h0
    · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (0 : Fin (5 ^ 2)))
      refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (5 : Fin (5 ^ 2)))
      rw [ciSup_pos (by decide : (0 : Fin (5 ^ 2)) ≠ 5), AlltopGabor.gram_05]
