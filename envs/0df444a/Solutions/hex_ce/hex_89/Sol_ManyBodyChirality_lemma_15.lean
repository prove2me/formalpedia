-- Prove2me | solution 1 for ManyBodyChirality.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:50:29.197816+00:00
-- url     : https://prove2.me/submissions/fe6e86b8-ac1a-42f6-bb3e-706912db0370

import Mathlib
import Definitions.hex_a9.hex_30.Def_ManyBodyChirality_ThreeQuditState

open Matrix

open ManyBodyChirality

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace L15

/-! ### Roots of unity -/

variable {d : ℕ} [NeZero d]

lemma omega_prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  have := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  convert this using 2

lemma omega_pow_mod (n : ℕ) : omega d ^ n = omega d ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, omega_prim.pow_eq_one, one_pow, one_mul]

/-- `E u = ω^{u.val}`. -/
noncomputable def E (u : ZMod d) : ℂ := omega d ^ u.val

lemma E_add (u v : ZMod d) : E (u + v) = E u * E v := by
  unfold E
  rw [← pow_add, ZMod.val_add, ← omega_pow_mod]

lemma E_zero : E (0 : ZMod d) = 1 := by simp [E]

lemma E_inj {u v : ZMod d} (h : E u = E v) : u = v := by
  unfold E at h
  exact ZMod.val_injective d (omega_prim.pow_inj (ZMod.val_lt u) (ZMod.val_lt v) h)

lemma E_ne_zero (u : ZMod d) : E u ≠ 0 := by
  unfold E
  exact pow_ne_zero _ (omega_prim.ne_zero (NeZero.ne d))

lemma E_neg (u : ZMod d) : E (-u) * E u = 1 := by
  rw [← E_add, neg_add_cancel, E_zero]

lemma E_star (u : ZMod d) : star (E u) = E (-u) := by
  have hn : ‖omega d‖ = 1 := omega_prim.norm'_eq_one (NeZero.ne d)
  have hE : ‖E u‖ = 1 := by unfold E; rw [norm_pow, hn, one_pow]
  have h1 : star (E u) * E u = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hE]
    simp
  have h2 := E_neg u
  calc star (E u) = star (E u) * (E (-u) * E u) := by rw [h2, mul_one]
    _ = E (-u) * (star (E u) * E u) := by ring
    _ = E (-u) := by rw [h1, mul_one]

lemma E_natCast (n : ℕ) : E (n : ZMod d) = omega d ^ n := by
  unfold E
  rw [ZMod.val_natCast, ← omega_pow_mod]

/-! ### Single-qudit Pauli algebra -/

lemma pauli_apply (a b i j : ZMod d) :
    pauliXZ d a b i j = if i = j + a then E (b * j) else 0 := rfl

lemma pauli_mul (a b c e : ZMod d) :
    pauliXZ d a b * pauliXZ d c e = E (b * c) • pauliXZ d (a + c) (b + e) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]
  simp only [pauli_apply]
  rw [Finset.sum_eq_single (j + c)]
  · simp only [if_true]
    by_cases h : i = j + (a + c)
    · rw [if_pos (by rw [h]; ring), if_pos h, ← E_add, ← E_add]
      congr 1; ring
    · rw [if_neg (by intro h'; apply h; rw [h']; ring), if_neg h]; simp
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauli_zero : pauliXZ d 0 0 = 1 := by
  ext i j
  rw [pauli_apply, Matrix.one_apply]
  simp [E_zero]

lemma pauli_conjT (a b : ZMod d) : (pauliXZ d a b)ᴴ = E (a * b) • pauliXZ d (-a) (-b) := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, pauli_apply, pauli_apply, smul_eq_mul]
  by_cases h : j = i + a
  · rw [if_pos h, if_pos (by rw [h]; ring), E_star, ← E_add]
    congr 1; rw [h]; ring
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [h']; ring)]; simp

lemma pauli_conjM (a b : ZMod d) : conjM (pauliXZ d a b) = pauliXZ d a (-b) := by
  ext i j
  simp only [conjM, Matrix.map_apply, pauli_apply]
  split_ifs
  · rw [E_star]; congr 1; ring
  · simp

lemma pauli_trace (a b : ZMod d) (h : (pauliXZ d a b).trace ≠ 0) : a = 0 ∧ b = 0 := by
  by_contra hab
  apply h
  rw [Matrix.trace]
  simp only [Matrix.diag, pauli_apply]
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
    simp only [add_zero, if_true]
    -- geometric sum of a nontrivial character vanishes
    have hshift : ∑ i : ZMod d, E (b * i) = E b * ∑ i : ZMod d, E (b * i) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod d))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Equiv.coe_addRight]
      rw [← E_add]; congr 1; ring
    have hEb : E b ≠ 1 := by
      intro h1; apply hb; apply E_inj; rw [h1, E_zero]
    have : (1 - E b) * ∑ i : ZMod d, E (b * i) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (sub_eq_zero.mp h0).symm hEb
    · exact h0
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h'
    apply ha
    have := congrArg (· - i) h'
    simpa using this.symm

lemma pauli_unitary (a b : ZMod d) : (pauliXZ d a b)ᴴ * pauliXZ d a b = 1 := by
  rw [pauli_conjT, Matrix.smul_mul, pauli_mul, smul_smul, ← E_add]
  rw [show a * b + -b * a = 0 by ring, E_zero, one_smul,
    show -a + a = 0 by ring, show -b + b = 0 by ring, pauli_zero]

lemma pauli_unitary' (a b : ZMod d) : pauliXZ d a b * (pauliXZ d a b)ᴴ = 1 := by
  rw [pauli_conjT, Matrix.mul_smul, pauli_mul, smul_smul, ← E_add]
  rw [show a * b + b * -a = 0 by ring, E_zero, one_smul,
    show a + -a = 0 by ring, show b + -b = 0 by ring, pauli_zero]

lemma pauli_ne_zero (a b : ZMod d) : pauliXZ d a b ≠ 0 := by
  intro h
  have := pauli_unitary a b
  rw [h, Matrix.mul_zero] at this
  have h1 := congrFun (congrFun this 0) 0
  simp at h1

lemma pauli_pow (a b : ZMod d) (n : ℕ) :
    ∃ φ : ZMod d, pauliXZ d a b ^ n = E φ • pauliXZ d (n * a) (n * b) := by
  induction n with
  | zero => exact ⟨0, by simp [E_zero, pauli_zero]⟩
  | succ n ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨φ + n * b * a, ?_⟩
    rw [pow_succ, hφ, Matrix.smul_mul, pauli_mul, smul_smul, ← E_add]
    congr 2 <;> push_cast <;> ring

lemma pauli_X_pow (n : ℕ) : pauliXZ d 1 0 ^ n = pauliXZ d n 0 := by
  induction n with
  | zero => simp [pauli_zero]
  | succ n ih =>
    rw [pow_succ, ih, pauli_mul]; simp [E_zero]

lemma pauli_Z_pow (n : ℕ) : pauliXZ d 0 1 ^ n = pauliXZ d 0 n := by
  induction n with
  | zero => simp [pauli_zero]
  | succ n ih =>
    rw [pow_succ, ih, pauli_mul]; simp [E_zero]

lemma pauli_eq_XZ (x z : ZMod d) :
    pauliXZ d x z = pauliXZ d 1 0 ^ x.val * pauliXZ d 0 1 ^ z.val := by
  rw [pauli_X_pow, pauli_Z_pow, pauli_mul]
  simp [E_zero, ZMod.natCast_zmod_val]

lemma conj_pow (C M : Matrix (ZMod d) (ZMod d) ℂ) (hC : Cᴴ * C = 1) (hC' : C * Cᴴ = 1)
    (n : ℕ) : C * M ^ n * Cᴴ = (C * M * Cᴴ) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact hC'
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc C * (M ^ n * M) * Cᴴ = C * M ^ n * (Cᴴ * C) * M * Cᴴ := by
          rw [hC]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = C * M ^ n * Cᴴ * (C * M * Cᴴ) := by simp only [Matrix.mul_assoc]

/-- Action of a single-qudit Clifford on Pauli operators, and the symplectic condition. -/
lemma clifford_action (C : Matrix (ZMod d) (ZMod d) ℂ) (hC : IsClifford d C) :
    ∃ A B A' B' : ZMod d, A * B' - A' * B = 1 ∧
      ∀ x z : ZMod d, ∃ c : ℂ, c ≠ 0 ∧
        C * pauliXZ d x z * Cᴴ = c • pauliXZ d (x * A + z * A') (x * B + z * B') := by
  obtain ⟨hU, ⟨A, B, c₁, h₁⟩, ⟨A', B', c₂, h₂⟩⟩ := hC
  have hCC : Cᴴ * C = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hCC' : C * Cᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hX : C * pauliXZ d 1 0 * Cᴴ = c₁ • pauliXZ d A B := h₁
  have hZ : C * pauliXZ d 0 1 * Cᴴ = c₂ • pauliXZ d A' B' := h₂
  -- nonvanishing of the phases
  have hc_ne : ∀ (M : Matrix (ZMod d) (ZMod d) ℂ) (a b : ZMod d) (c : ℂ),
      Mᴴ * M = 1 → C * M * Cᴴ = c • pauliXZ d a b → c ≠ 0 := by
    intro M a b c hM h hc
    rw [hc, zero_smul] at h
    have : (C * M * Cᴴ)ᴴ * (C * M * Cᴴ) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc C * (Mᴴ * Cᴴ) * (C * M * Cᴴ) = C * Mᴴ * (Cᴴ * C) * M * Cᴴ := by
            simp only [Matrix.mul_assoc]
        _ = C * (Mᴴ * M) * Cᴴ := by rw [hCC]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hM, Matrix.mul_one, hCC']
    rw [h, Matrix.mul_zero] at this
    have h1 := congrFun (congrFun this 0) 0
    simp at h1
  have hc₁ : c₁ ≠ 0 := hc_ne _ A B c₁ (pauli_unitary 1 0) hX
  have hc₂ : c₂ ≠ 0 := hc_ne _ A' B' c₂ (pauli_unitary 0 1) hZ
  have hsplit : ∀ M N : Matrix (ZMod d) (ZMod d) ℂ,
      C * (M * N) * Cᴴ = (C * M * Cᴴ) * (C * N * Cᴴ) := by
    intro M N
    calc C * (M * N) * Cᴴ = C * M * (Cᴴ * C) * N * Cᴴ := by
          rw [hCC]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (C * M * Cᴴ) * (C * N * Cᴴ) := by simp only [Matrix.mul_assoc]
  refine ⟨A, B, A', B', ?_, ?_⟩
  · have hZX : pauliXZ d 0 1 * pauliXZ d 1 0 =
        E (1 : ZMod d) • (pauliXZ d 1 0 * pauliXZ d 0 1) := by
      rw [pauli_mul, pauli_mul]; simp [E_zero]
    have hconj := congrArg (fun M => C * M * Cᴴ) hZX
    try simp only at hconj
    rw [Matrix.mul_smul, Matrix.smul_mul, hsplit, hsplit, hX, hZ] at hconj
    rw [smul_mul_smul_comm, smul_mul_smul_comm, pauli_mul, pauli_mul, smul_smul, smul_smul,
      smul_smul] at hconj
    rw [show A' + A = A + A' by ring, show B' + B = B + B' by ring] at hconj
    have hent := congrFun (congrFun hconj (A + A')) 0
    simp only [Matrix.smul_apply, pauli_apply, zero_add, if_true, mul_zero, E_zero, smul_eq_mul,
      mul_one] at hent
    have h2 : E (B' * A) = E (1 + B * A') := by
      rw [E_add]
      have hcc : c₂ * c₁ ≠ 0 := mul_ne_zero hc₂ hc₁
      have : c₂ * c₁ * E (B' * A) = c₂ * c₁ * (E (1 : ZMod d) * E (B * A')) := by
        rw [hent]; ring
      exact mul_left_cancel₀ hcc this
    have h3 := E_inj h2
    linear_combination h3
  · intro x z
    obtain ⟨φ, hφ⟩ := pauli_pow A B x.val
    obtain ⟨ψ, hψ⟩ := pauli_pow A' B' z.val
    refine ⟨c₁ ^ x.val * c₂ ^ z.val * (E φ * E ψ * E (((x.val : ℕ) : ZMod d) * B *
      (((z.val : ℕ) : ZMod d) * A'))), ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₁) (pow_ne_zero _ hc₂))
        (mul_ne_zero (mul_ne_zero (E_ne_zero _) (E_ne_zero _)) (E_ne_zero _))
    · rw [pauli_eq_XZ, hsplit, conj_pow C _ hCC hCC', conj_pow C _ hCC hCC', hX, hZ, smul_pow, smul_pow,
        hφ, hψ, smul_mul_smul_comm, smul_mul_smul_comm, pauli_mul, smul_smul, smul_smul]
      simp only [ZMod.natCast_zmod_val]
      congr 1
      ring

/-! ### Tensor products of Paulis -/

section tensor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_prod_pi {Q : Type} [Fintype Q] (f : ι → Q → ℂ) :
    ∑ x : (ι → Q), ∏ i, f i (x i) = ∏ i, ∑ q, f i q := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prodOp_mul (A B : ι → Matrix (ZMod d) (ZMod d) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, prodOp, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact sum_prod_pi (fun i q => A i (x i) q * B i q (y i))

lemma prodOp_conjT (A : ι → Matrix (ZMod d) (ZMod d) ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext x y
  simp [prodOp, Matrix.conjTranspose_apply, star_prod]

lemma prodOp_conjM (A : ι → Matrix (ZMod d) (ZMod d) ℂ) :
    conjM (prodOp A) = prodOp (fun i => conjM (A i)) := by
  ext x y
  simp [conjM, prodOp, star_prod]

lemma prodOp_smul (c : ι → ℂ) (A : ι → Matrix (ZMod d) (ZMod d) ℂ) :
    prodOp (fun i => c i • A i) = (∏ i, c i) • prodOp A := by
  ext x y
  simp [prodOp, Finset.prod_mul_distrib]

lemma prodOp_trace (A : ι → Matrix (ZMod d) (ZMod d) ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, prodOp, Matrix.of_apply]
  exact sum_prod_pi (fun i q => A i q q)

lemma prodOp_one : prodOp (fun _ : ι => (1 : Matrix (ZMod d) (ZMod d) ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `⊗ᵢ X^{aᵢ} Z^{bᵢ}`. -/
noncomputable def P3 (v : ι → ZMod d × ZMod d) : Matrix (ι → ZMod d) (ι → ZMod d) ℂ :=
  prodOp fun i => pauliXZ d (v i).1 (v i).2

lemma P3_mul (v w : ι → ZMod d × ZMod d) :
    P3 v * P3 w = (∏ i, E ((v i).2 * (w i).1)) • P3 (v + w) := by
  unfold P3
  rw [prodOp_mul]
  simp only [pauli_mul]
  rw [prodOp_smul]
  rfl

lemma P3_conjM (v : ι → ZMod d × ZMod d) :
    conjM (P3 v) = P3 (fun i => ((v i).1, -(v i).2)) := by
  unfold P3
  rw [prodOp_conjM]
  simp only [pauli_conjM]

lemma P3_zero : P3 (0 : ι → ZMod d × ZMod d) = 1 := by
  unfold P3
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, pauli_zero]
  exact prodOp_one

lemma P3_unitary (v : ι → ZMod d × ZMod d) : (P3 v)ᴴ * P3 v = 1 := by
  unfold P3
  rw [prodOp_conjT, prodOp_mul]
  simp only [pauli_unitary]
  exact prodOp_one

lemma P3_unitary' (v : ι → ZMod d × ZMod d) : P3 v * (P3 v)ᴴ = 1 := by
  unfold P3
  rw [prodOp_conjT, prodOp_mul]
  simp only [pauli_unitary']
  exact prodOp_one

lemma P3_trace_ne {u w : ι → ZMod d × ZMod d} (h : ((P3 u)ᴴ * P3 w).trace ≠ 0) : u = w := by
  unfold P3 at h
  rw [prodOp_conjT, prodOp_mul] at h
  simp only [pauli_conjT, Matrix.smul_mul, pauli_mul, smul_smul] at h
  rw [prodOp_smul, Matrix.trace_smul, prodOp_trace, smul_eq_mul] at h
  funext i
  have h' := right_ne_zero_of_mul h
  have hi : (pauliXZ d (-(u i).1 + (w i).1) (-(u i).2 + (w i).2)).trace ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h' i (Finset.mem_univ i)
  obtain ⟨h1, h2⟩ := pauli_trace _ _ hi
  ext
  · linear_combination -h1
  · linear_combination -h2

lemma P3_mulVec (v : ι → ZMod d × ZMod d) (ψ : (ι → ZMod d) → ℂ) (x : ι → ZMod d) :
    (P3 v *ᵥ ψ) x = (∏ i, E ((v i).2 * (x i - (v i).1))) * ψ (fun i => x i - (v i).1) := by
  simp only [Matrix.mulVec, dotProduct, P3, prodOp, Matrix.of_apply, pauli_apply]
  rw [Finset.sum_eq_single (fun i => x i - (v i).1)]
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (by ring)]
  · intro y _ hy
    have : ∃ i, y i ≠ x i - (v i).1 := by
      by_contra hc; push Not at hc; exact hy (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [if_neg]
    intro h'
    apply hi
    rw [h']; ring
  · intro h; exact absurd (Finset.mem_univ _) h

end tensor

/-! ### The three-qudit state of Lemma 15 -/

section lemma15

variable (p : ℕ) [NeZero (p ^ 2)]

/-- Reduction mod `p`. -/
noncomputable abbrev π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

lemma pp_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

lemma π_p : π p (p : ZMod (p ^ 2)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

lemma p_mul_of_π {a : ZMod (p ^ 2)} (ha : π p a = 0) : (p : ZMod (p ^ 2)) * a = 0 := by
  have h1 : (a.val : ZMod p) = 0 := by
    rw [← ha, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  rw [← ZMod.natCast_zmod_val a, hk, Nat.cast_mul, ← mul_assoc, pp_zero, zero_mul]

lemma π_of_p_mul {a : ZMod (p ^ 2)} (ha : (p : ZMod (p ^ 2)) * a = 0) (hp : 0 < p) : π p a = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have h1 : ((p * a.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact ha
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : p * p ∣ p * a.val := by rw [← pow_two]; exact h1
  exact Nat.dvd_of_mul_dvd_mul_left hp h2

/-- `t₀` as an element of `ZMod (p²)`. -/
noncomputable def t0 : ZMod (p ^ 2) := (((3 * (p + 1) / 2) % p : ℕ) : ZMod (p ^ 2))

/-- `2⁻¹` in `ZMod (p²)`. -/
noncomputable def h2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹

lemma two_h2 (hodd : Odd p) : (2 : ZMod (p ^ 2)) * h2 p = 1 := by
  unfold h2
  have hc : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.coprime_two_left.mpr hodd)
  have := ZMod.coe_mul_inv_eq_one 2 hc
  simpa using this

lemma p_t0 (hodd : Odd p) : (p : ZMod (p ^ 2)) * t0 p * 2 = 3 * p := by
  unfold t0
  obtain ⟨r, hr⟩ := hodd
  set N := 3 * (p + 1) / 2 with hN
  have h2N : 2 * N = 3 * (p + 1) := by rw [hN, hr]; omega
  have hdiv := Nat.div_add_mod N p
  -- 2 * (N % p) + 2 * p * (N / p) = 3 * p + 3
  have key : 2 * (N % p) + 2 * p * (N / p) = 3 * p + 3 := by
    have : 2 * (p * (N / p) + N % p) = 3 * (p + 1) := by rw [hdiv]; exact h2N
    linarith
  have hk : ((2 * (N % p) + 2 * p * (N / p) : ℕ) : ZMod (p ^ 2)) = ((3 * p + 3 : ℕ) : ZMod (p ^ 2)) := by
    rw [key]
  push_cast at hk
  have hpp := pp_zero p
  linear_combination (p : ZMod (p ^ 2)) * hk - (2 * ((N / p : ℕ) : ZMod (p ^ 2)) - 3) * hpp

/-- Vectors of the generators. -/
def v123 : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) := fun _ => (1, 1)
def v12 : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) := ![((p : ZMod (p ^ 2)), 0), (0, p), (0, 0)]
def v23 : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) := ![(0, 0), ((p : ZMod (p ^ 2)), 0), (0, p)]
def v31 : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) := ![(0, (p : ZMod (p ^ 2))), (0, 0), (p, 0)]

lemma S123_eq : S123 p = E (t0 p) • P3 (v123 p) := by
  unfold S123 t0 P3 v123
  rw [E_natCast]

lemma S12_eq : S12 p = P3 (v12 p) := by
  unfold S12 P3 v12
  congr 1
  funext i
  fin_cases i <;> simp [pauli_zero]

lemma S23_eq : S23 p = P3 (v23 p) := by
  unfold S23 P3 v23
  congr 1
  funext i
  fin_cases i <;> simp [pauli_zero]

lemma S31_eq : S31 p = P3 (v31 p) := by
  unfold S31 P3 v31
  congr 1
  funext i
  fin_cases i <;> simp [pauli_zero]

/-- The phase of the common fixed vector. -/
noncomputable def Φ (x : Fin 3 → ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  (x 0 - x 2) * (x 1 - x 2) + x 2 * t0 p + x 2 * ((x 0 - x 2) + (x 1 - x 2)) +
    3 * x 2 * (x 2 - 1) * h2 p

/-- A common fixed vector of the four generators. -/
noncomputable def ψ (x : Fin 3 → ZMod (p ^ 2)) : ℂ :=
  if π p (x 0 - x 2) = 0 then E (Φ p x) else 0

lemma ψ_ne : ψ p ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [ψ, Pi.zero_apply, sub_self, map_zero, if_true] at this
  have h0 : Φ p 0 = 0 := by simp [Φ]
  rw [h0, E_zero] at this
  exact one_ne_zero this

lemma fix_S12 : P3 (v12 p) *ᵥ ψ p = ψ p := by
  funext x
  rw [P3_mulVec]
  simp only [Fin.prod_univ_three, v12, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, E_zero, one_mul, mul_one,
    sub_zero]
  simp only [ψ]
  have hs : π p (x 0 - p - x 2) = π p (x 0 - x 2) := by
    rw [show x 0 - p - x 2 = (x 0 - x 2) - p by ring, map_sub, π_p, sub_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, sub_zero] at hs ⊢
  rw [hs]
  split_ifs
  · rw [← E_add]; congr 1; unfold Φ; simp; ring
  · simp

lemma fix_S23 : P3 (v23 p) *ᵥ ψ p = ψ p := by
  funext x
  rw [P3_mulVec]
  simp only [Fin.prod_univ_three, v23, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, E_zero, one_mul, mul_one,
    sub_zero]
  simp only [ψ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, sub_zero]
  split_ifs with h
  · rw [← E_add]; congr 1; unfold Φ
    have hpa := p_mul_of_π p h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, sub_zero]
    linear_combination (-1 : ZMod (p ^ 2)) * hpa
  · simp

lemma fix_S31 (hodd : Odd p) : P3 (v31 p) *ᵥ ψ p = ψ p := by
  funext x
  rw [P3_mulVec]
  simp only [Fin.prod_univ_three, v31, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, E_zero, one_mul, mul_one,
    sub_zero]
  simp only [ψ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, sub_zero]
  have hs : π p (x 0 - (x 2 - p)) = π p (x 0 - x 2) := by
    rw [show x 0 - (x 2 - p) = (x 0 - x 2) + p by ring, map_add, π_p, add_zero]
  rw [hs]
  split_ifs with h
  · rw [← E_add]; congr 1; unfold Φ
    have hpa := p_mul_of_π p h
    have hpp := pp_zero p
    have h2' := two_h2 p hodd
    have hpt := p_t0 p hodd
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, sub_zero]
    linear_combination hpa - 3 * (p : ZMod (p ^ 2)) * x 2 * h2' + (3 * h2 p - 1) * hpp -
      h2 p * hpt + (p : ZMod (p ^ 2)) * t0 p * h2'
  · simp

lemma fix_S123 (hodd : Odd p) : (E (t0 p) • P3 (v123 p)) *ᵥ ψ p = ψ p := by
  funext x
  rw [Matrix.smul_mulVec, Pi.smul_apply, P3_mulVec, smul_eq_mul]
  simp only [Fin.prod_univ_three, v123, one_mul]
  simp only [ψ]
  have hs : π p ((x 0 - 1) - (x 2 - 1)) = π p (x 0 - x 2) := by
    rw [show (x 0 - 1) - (x 2 - 1) = x 0 - x 2 by ring]
  rw [hs]
  split_ifs with h
  · rw [← E_add, ← E_add, ← E_add, ← E_add]; congr 1; unfold Φ
    have h2' := two_h2 p hodd
    linear_combination (-3 * (x 2 - 1)) * h2'
  · simp


lemma E_prod {ι : Type} [Fintype ι] {d : ℕ} [NeZero d] (f : ι → ZMod d) :
    ∏ i, E (f i) = E (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, E_add]

/-- The generating set. -/
def G : Set (Matrix (Fin 3 → ZMod (p ^ 2)) (Fin 3 → ZMod (p ^ 2)) ℂ) :=
  {S123 p, S12 p, S23 p, S31 p}

/-- Integer combinations of the generator vectors. -/
def comb (e : Fin 4 → ZMod (p ^ 2)) : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) :=
  e 0 • v123 p + e 1 • v12 p + e 2 • v23 p + e 3 • v31 p

lemma comb_add (e e' : Fin 4 → ZMod (p ^ 2)) : comb p e + comb p e' = comb p (e + e') := by
  funext i
  simp only [comb, Pi.add_apply, Pi.smul_apply]
  ext <;> simp <;> ring

lemma closure_inv (hodd : Odd p) :
    ∀ O ∈ Submonoid.closure (G p),
      (∃ (u : ZMod (p ^ 2)) (e : Fin 4 → ZMod (p ^ 2)), O = E u • P3 (comb p e)) ∧
        O *ᵥ ψ p = ψ p := by
  intro O hO
  induction hO using Submonoid.closure_induction with
  | mem x hx =>
    simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨⟨t0 p, ![1, 0, 0, 0], ?_⟩, ?_⟩
      · rw [S123_eq]; congr 2; funext i; simp [comb]
      · rw [S123_eq]; exact fix_S123 p hodd
    · refine ⟨⟨0, ![0, 1, 0, 0], ?_⟩, ?_⟩
      · rw [S12_eq, E_zero, one_smul]; congr 1; funext i; simp [comb]
      · rw [S12_eq]; exact fix_S12 p
    · refine ⟨⟨0, ![0, 0, 1, 0], ?_⟩, ?_⟩
      · rw [S23_eq, E_zero, one_smul]; congr 1; funext i; simp [comb]
      · rw [S23_eq]; exact fix_S23 p
    · refine ⟨⟨0, ![0, 0, 0, 1], ?_⟩, ?_⟩
      · rw [S31_eq, E_zero, one_smul]; congr 1; funext i; simp [comb]
      · rw [S31_eq]; exact fix_S31 p hodd
  | one =>
    refine ⟨⟨0, 0, ?_⟩, Matrix.one_mulVec _⟩
    have : comb p 0 = 0 := by funext i; simp [comb]
    rw [this, P3_zero, E_zero, one_smul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨u, e, hxe⟩, hxψ⟩ := ihx
    obtain ⟨⟨u', e', hye⟩, hyψ⟩ := ihy
    refine ⟨⟨u + u' + ∑ i, ((comb p e) i).2 * ((comb p e') i).1, e + e', ?_⟩, ?_⟩
    · rw [hxe, hye, smul_mul_smul_comm, P3_mul, smul_smul, comb_add, E_prod, ← E_add, ← E_add]
    · rw [← Matrix.mulVec_mulVec, hyψ, hxψ]

lemma closure_finite (hodd : Odd p) :
    (Submonoid.closure (G p) :
      Set (Matrix (Fin 3 → ZMod (p ^ 2)) (Fin 3 → ZMod (p ^ 2)) ℂ)).Finite := by
  apply (Set.finite_range (fun q : ZMod (p ^ 2) × (Fin 4 → ZMod (p ^ 2)) =>
    E q.1 • P3 (comb p q.2))).subset
  intro O hO
  obtain ⟨⟨u, e, h⟩, _⟩ := closure_inv p hodd O hO
  exact ⟨(u, e), h.symm⟩

lemma card_space : (Fintype.card (Fin 3 → ZMod (p ^ 2)) : ℂ) = ((p ^ 2 : ℕ) : ℂ) ^ 3 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring

lemma rho_eq (hodd : Odd p) : rho123 p =
    (((p ^ 2 : ℕ) : ℂ) ^ 3)⁻¹ • ∑ O ∈ (closure_finite p hodd).toFinset, O := by
  unfold rho123 stabState
  have hG : (Submonoid.closure ({S123 p, S12 p, S23 p, S31 p} :
      Set (Matrix (Fin 3 → ZMod (p ^ 2)) (Fin 3 → ZMod (p ^ 2)) ℂ))) =
      Submonoid.closure (G p) := rfl
  rw [hG, finsum_mem_eq_finite_toFinset_sum _ (closure_finite p hodd), Fintype.card_fin]

/-- The Pauli coefficient of a generator of the form `P3 v` in `ρ₁₂₃` is `1`. -/
lemma trace_coef (hodd : Odd p) (v : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2))
    (hv : P3 v ∈ Submonoid.closure (G p)) (hfix : P3 v *ᵥ ψ p = ψ p) :
    ((P3 v)ᴴ * rho123 p).trace = 1 := by
  rw [rho_eq p hodd, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_eq_single (P3 v)]
  · rw [P3_unitary, Matrix.trace_one, card_space, smul_eq_mul]
    have : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by
      have := NeZero.ne (p ^ 2); exact_mod_cast this
    field_simp
  · intro O hO hne
    rw [Set.Finite.mem_toFinset] at hO
    obtain ⟨⟨u, e, hOe⟩, hOψ⟩ := closure_inv p hodd O hO
    by_contra htr
    rw [hOe, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
    have hv' := P3_trace_ne (right_ne_zero_of_mul htr)
    apply hne
    rw [hOe, ← hv'] at hOψ ⊢
    rw [Matrix.smul_mulVec, hfix] at hOψ
    have hu : E u = 1 := by
      have h0 := congrFun hOψ 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      have hψ0 : ψ p 0 ≠ 0 := by
        simp only [ψ, Pi.zero_apply, sub_self, map_zero, if_true]
        have : Φ p 0 = 0 := by simp [Φ]
        rw [this, E_zero]; exact one_ne_zero
      have := mul_right_cancel₀ hψ0 (h0.trans (one_mul _).symm)
      exact this
    rw [hu, one_smul]
  · intro h
    exact absurd (by rw [Set.Finite.mem_toFinset]; exact hv) h

/-- Conjugating by a tensor product of Cliffords. -/
lemma clifford3 (C : Fin 3 → Matrix (ZMod (p ^ 2)) (ZMod (p ^ 2)) ℂ)
    (hC : ∀ i, IsClifford (p ^ 2) (C i)) :
    ∃ A B A' B' : Fin 3 → ZMod (p ^ 2), (∀ i, A i * B' i - A' i * B i = 1) ∧
      ∀ v : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2), ∃ c : ℂ, c ≠ 0 ∧
        prodOp C * P3 v * (prodOp C)ᴴ =
          c • P3 (fun i => ((v i).1 * A i + (v i).2 * A' i, (v i).1 * B i + (v i).2 * B' i)) := by
  choose A B A' B' hdet hact using fun i => clifford_action (C i) (hC i)
  refine ⟨A, B, A', B', hdet, fun v => ?_⟩
  choose c hc0 hcv using fun i => hact i (v i).1 (v i).2
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr (fun i _ => hc0 i), ?_⟩
  unfold P3
  rw [prodOp_conjT, prodOp_mul, prodOp_mul]
  simp only [hcv]
  rw [prodOp_smul]

lemma prodOp_unitary (C : Fin 3 → Matrix (ZMod (p ^ 2)) (ZMod (p ^ 2)) ℂ)
    (hC : ∀ i, IsClifford (p ^ 2) (C i)) : (prodOp C)ᴴ * prodOp C = 1 := by
  rw [prodOp_conjT, prodOp_mul]
  have : ∀ i, (C i)ᴴ * C i = 1 := by
    intro i
    have := Matrix.mem_unitaryGroup_iff'.mp (hC i).1
    rwa [Matrix.star_eq_conjTranspose] at this
  simp only [this]
  exact prodOp_one

lemma conjM_smul_sum {n : Type} (k : ℂ) (T : Finset (Matrix n n ℂ)) :
    conjM (k • ∑ O ∈ T, O) = star k • ∑ O ∈ T, conjM O := by
  ext x y
  simp [conjM, Matrix.sum_apply, star_sum]

lemma conjM_smul {n : Type} (k : ℂ) (M : Matrix n n ℂ) : conjM (k • M) = star k • conjM M := by
  ext x y
  simp [conjM]

lemma key_vec (hodd : Odd p) (C : Fin 3 → Matrix (ZMod (p ^ 2)) (ZMod (p ^ 2)) ℂ)
    (hC : ∀ i, IsClifford (p ^ 2) (C i))
    (hρ : prodOp C * rho123 p * (prodOp C)ᴴ = conjM (rho123 p))
    (A B A' B' : Fin 3 → ZMod (p ^ 2))
    (hact : ∀ v : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2), ∃ c : ℂ, c ≠ 0 ∧
        prodOp C * P3 v * (prodOp C)ᴴ =
          c • P3 (fun i => ((v i).1 * A i + (v i).2 * A' i, (v i).1 * B i + (v i).2 * B' i)))
    (v : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2)) (hv : P3 v ∈ Submonoid.closure (G p))
    (hfix : P3 v *ᵥ ψ p = ψ p) :
    ∃ e : Fin 4 → ZMod (p ^ 2),
      (fun i => ((v i).1 * A i + (v i).2 * A' i, (v i).1 * B i + (v i).2 * B' i)) =
        fun i => ((comb p e i).1, -(comb p e i).2) := by
  obtain ⟨c, hc0, hcv⟩ := hact v
  set u : Fin 3 → ZMod (p ^ 2) × ZMod (p ^ 2) :=
    fun i => ((v i).1 * A i + (v i).2 * A' i, (v i).1 * B i + (v i).2 * B' i) with hu
  have hU := prodOp_unitary p C hC
  have htr : ((P3 u)ᴴ * conjM (rho123 p)).trace ≠ 0 := by
    rw [← hρ]
    have hPu : P3 u = c⁻¹ • (prodOp C * P3 v * (prodOp C)ᴴ) := by
      rw [hcv, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hPu, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have e1 : prodOp C * ((P3 v)ᴴ * (prodOp C)ᴴ) * (prodOp C * rho123 p * (prodOp C)ᴴ) =
        prodOp C * ((P3 v)ᴴ * rho123 p * (prodOp C)ᴴ) := by
      calc prodOp C * ((P3 v)ᴴ * (prodOp C)ᴴ) * (prodOp C * rho123 p * (prodOp C)ᴴ)
          = prodOp C * (P3 v)ᴴ * ((prodOp C)ᴴ * prodOp C) * rho123 p * (prodOp C)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = prodOp C * ((P3 v)ᴴ * rho123 p * (prodOp C)ᴴ) := by
            rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
      trace_coef p hodd v hv hfix, mul_one]
    exact star_ne_zero.mpr (inv_ne_zero hc0)
  rw [rho_eq p hodd, conjM_smul_sum, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, smul_eq_mul] at htr
  obtain ⟨O, hO, hOtr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul htr)
  rw [Set.Finite.mem_toFinset] at hO
  obtain ⟨⟨u', e, hOe⟩, _⟩ := closure_inv p hodd O hO
  rw [hOe, conjM_smul, P3_conjM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hOtr
  exact ⟨e, P3_trace_ne (right_ne_zero_of_mul hOtr)⟩

lemma comb0 (e : Fin 4 → ZMod (p ^ 2)) : comb p e 0 = (e 0 + e 1 * p, e 0 + e 3 * p) := by
  show e 0 • v123 p 0 + e 1 • v12 p 0 + e 2 • v23 p 0 + e 3 • v31 p 0 = _
  ext <;> simp [v123, v12, v23, v31] <;> ring
lemma comb1 (e : Fin 4 → ZMod (p ^ 2)) : comb p e 1 = (e 0 + e 2 * p, e 0 + e 1 * p) := by
  show e 0 • v123 p 1 + e 1 • v12 p 1 + e 2 • v23 p 1 + e 3 • v31 p 1 = _
  ext <;> simp [v123, v12, v23, v31] <;> ring
lemma comb2 (e : Fin 4 → ZMod (p ^ 2)) : comb p e 2 = (e 0 + e 3 * p, e 0 + e 2 * p) := by
  show e 0 • v123 p 2 + e 1 • v12 p 2 + e 2 • v23 p 2 + e 3 • v31 p 2 = _
  ext <;> simp [v123, v12, v23, v31] <;> ring

end lemma15

end L15

theorem solution (p : ℕ) [NeZero (p ^ 2)] (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ ∃ C : Fin 3 → Matrix (ZMod (p ^ 2)) (ZMod (p ^ 2)) ℂ, (∀ i, IsClifford (p ^ 2) (C i)) ∧
      prodOp C * rho123 p * (prodOp C)ᴴ = conjM (rho123 p) := by
  rintro ⟨C, hC, hρ⟩
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp0 : 0 < p := hp.pos
  obtain ⟨A, B, A', B', hdet, hact⟩ := L15.clifford3 p C hC
  have hS12 : L15.P3 (L15.v12 p) ∈ Submonoid.closure (L15.G p) := by
    rw [← L15.S12_eq]; exact Submonoid.subset_closure (by simp [L15.G])
  have hS23 : L15.P3 (L15.v23 p) ∈ Submonoid.closure (L15.G p) := by
    rw [← L15.S23_eq]; exact Submonoid.subset_closure (by simp [L15.G])
  have hS31 : L15.P3 (L15.v31 p) ∈ Submonoid.closure (L15.G p) := by
    rw [← L15.S31_eq]; exact Submonoid.subset_closure (by simp [L15.G])
  obtain ⟨e, he⟩ := L15.key_vec p hodd C hC hρ A B A' B' hact _ hS12 (L15.fix_S12 p)
  obtain ⟨f, hf⟩ := L15.key_vec p hodd C hC hρ A B A' B' hact _ hS23 (L15.fix_S23 p)
  obtain ⟨g, hg⟩ := L15.key_vec p hodd C hC hρ A B A' B' hact _ hS31 (L15.fix_S31 p hodd)
  have E0 := congrFun he 0
  have E1 := congrFun he 1
  have E2 := congrFun he 2
  have F0 := congrFun hf 0
  have F1 := congrFun hf 1
  have F2 := congrFun hf 2
  have G0 := congrFun hg 0
  have G1 := congrFun hg 1
  have G2 := congrFun hg 2
  simp only [L15.comb0, L15.comb1, L15.comb2, L15.v12, L15.v23, L15.v31, Prod.ext_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero, zero_add] at E0 E1 E2 F0 F1 F2 G0 G1 G2
  obtain ⟨e0a, e0b⟩ := E0
  obtain ⟨e1a, e1b⟩ := E1
  obtain ⟨e2a, e2b⟩ := E2
  obtain ⟨f0a, f0b⟩ := F0
  obtain ⟨f1a, f1b⟩ := F1
  obtain ⟨f2a, f2b⟩ := F2
  obtain ⟨g0a, g0b⟩ := G0
  obtain ⟨g1a, g1b⟩ := G1
  obtain ⟨g2a, g2b⟩ := G2
  set P : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) with hP
  -- relations divisible by p
  have r1 : P * B 0 = 0 := by linear_combination e0b + e2a
  have r2 : P * A' 1 = 0 := by linear_combination e1a + e2b
  have r3 : P * (B' 1 + A 0) = 0 := by linear_combination e1b + e0a
  have r4 : P * B 1 = 0 := by linear_combination f1b + f0a
  have r5 : P * A' 2 = 0 := by linear_combination f2a + f0b
  have r6 : P * (B' 2 + A 1) = 0 := by linear_combination f2b + f1a
  have r7 : P * B 2 = 0 := by linear_combination g2b + g1a
  have r8 : P * A' 0 = 0 := by linear_combination g0a + g1b
  have r9 : P * (B' 0 + A 2) = 0 := by linear_combination g0b + g2a
  have q1 := L15.π_of_p_mul p r1 hp0
  have q2 := L15.π_of_p_mul p r2 hp0
  have q3 := L15.π_of_p_mul p r3 hp0
  have q4 := L15.π_of_p_mul p r4 hp0
  have q5 := L15.π_of_p_mul p r5 hp0
  have q6 := L15.π_of_p_mul p r6 hp0
  have q7 := L15.π_of_p_mul p r7 hp0
  have q8 := L15.π_of_p_mul p r8 hp0
  have q9 := L15.π_of_p_mul p r9 hp0
  rw [map_add] at q3 q6 q9
  have d0 := congrArg (L15.π p) (hdet 0)
  have d1 := congrArg (L15.π p) (hdet 1)
  have d2 := congrArg (L15.π p) (hdet 2)
  rw [map_sub, map_mul, map_mul, map_one] at d0 d1 d2
  set x := L15.π p (A 0)
  set y := L15.π p (A 1)
  set z := L15.π p (A 2)
  have h0 : x * (-z) = 1 := by
    rw [q1, q8] at d0
    linear_combination d0 - x * q9
  have h1 : y * (-x) = 1 := by
    rw [q4, q2] at d1
    linear_combination d1 - y * q3
  have h2 : z * (-y) = 1 := by
    rw [q7, q5] at d2
    linear_combination d2 - z * q6
  have := Fact.mk hp
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨x * y * z, by linear_combination (y * (-x) * (z * (-y))) * h0 + z * (-y) * h1 + h2⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
