-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_4_17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:54:18.866536+00:00
-- url     : https://prove2.me/submissions/e1d92095-489b-4ec1-9114-888047e2fde6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_92.hex_d3.Thm_LabelSymmetricCollision215_Collision_lemma_4_3
import Theorems.hex_65.hex_9c.Thm_LabelSymmetricCollision215_Collision_lemma_3_2
import Theorems.hex_b2.hex_b4.Thm_LabelSymmetricCollision215_Collision_lemma_3_4
import Theorems.hex_0c.hex_d7.Thm_LabelSymmetricCollision215_Collision_lemma_3_5
import Theorems.hex_e5.hex_1f.Thm_LabelSymmetricCollision215_Collision_corollary_4_16

set_option autoImplicit false

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace L36


lemma omega_prim (N : ℕ) [NeZero N] : IsPrimitiveRoot (omega N) N := by
  unfold omega; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

lemma omega_pow_mod (N : ℕ) [NeZero N] (k : ℕ) : omega N ^ k = omega N ^ (k % N) := by
  have h := omega_prim N
  conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

lemma omega_norm (N : ℕ) [NeZero N] : ‖omega N‖ = 1 :=
  (omega_prim N).norm'_eq_one (NeZero.ne N)

lemma conj_omega_pow (N : ℕ) [NeZero N] (k : ℕ) : conj (omega N ^ k) = (omega N ^ k)⁻¹ := by
  have h : ‖omega N ^ k‖ = 1 := by rw [norm_pow, omega_norm, one_pow]
  have hne : omega N ^ k ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  rw [Complex.inv_def, ← Complex.sq_norm, h]; simp

lemma phase_add (N : ℕ) [NeZero N] (p z c : ZMod N) :
    phase p (z + c) = phase p z * phase p c := by
  unfold phase
  rw [← pow_add, ← mul_add, omega_pow_mod, omega_pow_mod N (p.val * (z.val + c.val)),
    ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

lemma phase_comm (N : ℕ) (p z : ZMod N) : phase p z = phase z p := by
  unfold phase; rw [mul_comm]

/-- Orthogonality of the characters of `ZMod N`. -/
lemma phase_orth (N : ℕ) [NeZero N] (z z' : ZMod N) :
    ∑ p : ZMod N, phase p z' * conj (phase p z) = if z = z' then (N : ℂ) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  set ζ : ℂ := omega (n + 1) ^ z'.val * conj (omega (n + 1) ^ z.val) with hζ
  have hterm : ∀ p : ZMod (n + 1), phase p z' * conj (phase p z) = ζ ^ p.val := by
    intro p
    unfold phase
    simp only [hζ, mul_pow, map_pow, ← pow_mul]
    ring_nf
  simp_rw [hterm]
  have hsum : ∑ p : ZMod (n + 1), ζ ^ p.val = ∑ k ∈ Finset.range (n + 1), ζ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (n + 1)
  rw [hsum]
  have hω := omega_prim (n + 1)
  have hpow : ∀ k : ℕ, omega (n + 1) ^ (k * (n + 1)) = 1 := fun k => by
    rw [mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hζN : ζ ^ (n + 1) = 1 := by
    rw [hζ, conj_omega_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, hpow, hpow, inv_one, mul_one]
  by_cases hzz : z = z'
  · subst hzz
    have : ζ = 1 := by
      rw [hζ, conj_omega_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (hω.ne_zero (NeZero.ne _))
    rw [this]; simp
  · rw [if_neg hzz]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, conj_omega_pow, mul_inv_eq_one₀ (pow_ne_zero _ (hω.ne_zero (NeZero.ne _)))] at h1
      have := (hω.pow_inj (ZMod.val_lt z') (ZMod.val_lt z)) h1
      exact hzz (ZMod.val_injective _ this).symm
    rw [geom_sum_eq hne, hζN, sub_self, zero_div]


lemma mat_apply' {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
lemma mat_apply_fun {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := mat_apply' a v i

lemma mat_mat' {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : Matrix ι κ ℂ) (b : Matrix κ μ ℂ) (v : H μ) :
    mat a (mat b v) = mat (a * b) v := by
  apply PiLp.ext; intro i
  simp only [mat_apply', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma sqrtN_ne (N : ℕ) [NeZero N] : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  exact_mod_cast this.ne'

lemma sqrtN_sq (N : ℕ) : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]; simp

/-- The Fourier sum `Σ_p F(z,p) conj F(z',p)`. -/
lemma fourier_orth (N : ℕ) [NeZero N] (z z' : ZMod N) :
    ∑ p : ZMod N, LabelSymmetricCollision215.Collision.fourier z p *
      conj (LabelSymmetricCollision215.Collision.fourier z' p) = if z = z' then 1 else 0 := by
  have h := phase_orth N z z'
  simp only [LabelSymmetricCollision215.Collision.fourier, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  have e : ∀ p : ZMod N, conj (phase p z) / ((Real.sqrt N : ℝ) : ℂ) *
      (phase p z' / ((Real.sqrt N : ℝ) : ℂ)) = (phase p z' * conj (phase p z)) / N := by
    intro p
    rw [div_mul_div_comm, sqrtN_sq, mul_comm]
  rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_div, h]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs <;> simp [hN]

lemma fourierReg_unitary (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N] :
    fourierReg M N W * star (fourierReg M N W) = 1 := by
  classical
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, fourierReg]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, apply_ite star]
  rw [fourier_orth]
  obtain ⟨⟨x, z⟩, w⟩ := a
  obtain ⟨⟨x', z'⟩, w'⟩ := a'
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> by_cases h3 : z = z' <;> simp [h1, h2, h3]

lemma fourier_shift_orth (N : ℕ) [NeZero N] (c p p' : ZMod N) :
    ∑ z : ZMod N, conj (LabelSymmetricCollision215.Collision.fourier (z + c) p) *
      LabelSymmetricCollision215.Collision.fourier z p' = if p = p' then phase p c else 0 := by
  simp only [LabelSymmetricCollision215.Collision.fourier, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal]
  have e : ∀ z : ZMod N, phase p (z + c) / ((Real.sqrt N : ℝ) : ℂ) *
      (conj (phase p' z) / ((Real.sqrt N : ℝ) : ℂ)) =
        phase p c * (phase z p * conj (phase z p')) / N := by
    intro z
    rw [div_mul_div_comm, sqrtN_sq, phase_add, phase_comm N p z, phase_comm N p' z]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.sum_div, ← Finset.mul_sum, phase_orth]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : p = p'
  · subst h; simp [hN]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

lemma fourier_oracle (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N]
    (f : Input M N) :
    star (fourierReg M N W) * Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) *
      fourierReg M N W = Matrix.diagonal (fun r : Reg M N W => phase r.1.2 (f r.1.1)) := by
  classical
  ext a a'
  simp only [Matrix.mul_apply, Matrix.star_apply, fourierReg, Matrix.kronecker,
    Matrix.kroneckerMap_apply, QAlgorithms.xorOracle, Matrix.of_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ite_and]
  simp [apply_ite star]
  rw [fourier_shift_orth]
  obtain ⟨⟨x, z⟩, w⟩ := a
  obtain ⟨⟨x', z'⟩, w'⟩ := a'
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> by_cases h3 : z = z' <;>
    simp [h1, h2, h3, eq_comm]

lemma swap_none_none (N : ℕ) [NeZero N] : swapCell N none none = 0 := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_none_some (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N none (some y) = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_some_none (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N (some y) none = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]
lemma swap_some_some (N : ℕ) [NeZero N] (y y' : ZMod N) :
    swapCell N (some y) (some y') = (if y = y' then 1 else 0) - 1 / (N : ℂ) := by
  simp only [swapCell, emptyAmplitude, uniformAmplitude, Option.some.injEq, reduceCtorEq,
    if_false, mul_zero, sub_zero, add_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, sqrtN_sq]

lemma swap_sq (N : ℕ) [NeZero N] : swapCell N * swapCell N = 1 := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  rcases a with _ | y <;> rcases b with _ | y'
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_none, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, if_true]
    rw [div_mul_div_comm, one_mul, hs]; field_simp
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_some, zero_add,
      reduceCtorEq, if_false, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_none, mul_zero, swap_some_some, zero_add,
      reduceCtorEq, if_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_some, swap_some_some, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, hs]
    split_ifs <;> field_simp <;> ring

lemma compressCell_eq (N : ℕ) [NeZero N] :
    compressCell N = swapCell N *
      (Matrix.of (fun c (y : ZMod N) => if c = some y then (1 : ℂ) else 0)) := by
  classical
  ext a y
  rw [Matrix.mul_apply]
  simp [compressCell]

lemma recording_compress (N : ℕ) [NeZero N] (p : ZMod N) :
    recordingCell N p * compressCell N = compressCell N * Matrix.diagonal (phase p) := by
  classical
  set E : Matrix (Option (ZMod N)) (ZMod N) ℂ :=
    Matrix.of (fun c y => if c = some y then 1 else 0) with hE
  set Dx : Matrix (Option (ZMod N)) (Option (ZMod N)) ℂ := Matrix.diagonal (fun a => match a with
    | none => 1 | some y => phase p y) with hDx
  have hDE : Dx * E = E * Matrix.diagonal (phase p) := by
    ext c y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases c with _ | c
    · simp [hE]
    · by_cases h : c = y
      · subst h; simp [hE]
      · simp [hE, h]
  rw [compressCell_eq, ← hE]
  show swapCell N * Dx * swapCell N * (swapCell N * E) = swapCell N * E * Matrix.diagonal (phase p)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (swapCell N) (swapCell N) E, swap_sq, Matrix.one_mul,
    Matrix.mul_assoc, hDE, Matrix.mul_assoc]

lemma compressCell_sum (N : ℕ) [NeZero N] (a : Option (ZMod N)) :
    ∑ y, compressCell N a y = ((Real.sqrt N : ℝ) : ℂ) * emptyAmplitude a := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  rcases a with _ | y'
  · simp only [compressCell, swap_none_some, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, emptyAmplitude, if_true, mul_one]
    rw [← hs]; field_simp
  · simp only [compressCell, swap_some_some, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      emptyAmplitude, reduceCtorEq, if_false, mul_zero]
    field_simp; ring

lemma sum_agree {M : ℕ} {α : Type} [Fintype α] [DecidableEq α] (d : Fin M → α) (x0 : Fin M)
    (G : (Fin M → α) → ℂ) :
    ∑ d' : Fin M → α, (if ∀ j, j ≠ x0 → d j = d' j then G d' else 0) =
      ∑ c : α, G (Function.update d x0 c) := by
  classical
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun d' : Fin M → α => ∀ j, j ≠ x0 → d j = d' j) =
      Finset.univ.image (fun c => Function.update d x0 c) := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨d' x0, ?_⟩
      funext j
      by_cases hj : j = x0
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · rintro ⟨c, rfl⟩ j hj
      rw [Function.update_of_ne hj]
  rw [himg, Finset.sum_image]
  intro c₁ _ c₂ _ h
  exact Function.update_injective d x0 h

lemma compress_apply (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (v : H (Reg M N W × Input M N)) (r : Reg M N W) (d : DB M N) :
    compress M N W v (r, d) = ∑ f : Input M N, (∏ x, compressCell N (d x) (f x)) * v (r, f) := by
  classical
  unfold compress
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma compress_lift (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (G : Matrix (Reg M N W) (Reg M N W) ℂ) (v : H (Reg M N W × Input M N)) :
    compress M N W (WithLp.toLp 2 (fun b => ∑ r', G b.1 r' * v (r', b.2))) =
      mat (fun a b => if a.2 = b.2 then G a.1 b.1 else 0) (compress M N W v) := by
  apply PiLp.ext
  rintro ⟨r, d⟩
  rw [compress_apply, mat_apply_fun, Fintype.sum_prod_type]
  simp only [WithLp.ofLp_toLp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    compress_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun f _ => ?_
  ring

lemma recording_compress_entry (N : ℕ) [NeZero N] (p : ZMod N) (a : Option (ZMod N)) (y : ZMod N) :
    ∑ c, recordingCell N p a c * compressCell N c y = compressCell N a y * phase p y := by
  have h := congrFun (congrFun (recording_compress N p) a) y
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
  exact h

lemma prod_split {M : ℕ} {α β : Type} (g : α → β → ℂ) (d : Fin M → α) (f : Fin M → β)
    (x0 : Fin M) (c : α) :
    ∏ x, g (Function.update d x0 c x) (f x) =
      g c (f x0) * ∏ x ∈ Finset.univ.erase x0, g (d x) (f x) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x0), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

lemma compress_phase (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (v : H (Reg M N W × Input M N)) :
    compress M N W (WithLp.toLp 2 (fun b => phase b.1.1.2 (b.2 b.1.1.1) * v b)) =
      recordingOracle M N W (compress M N W v) := by
  apply PiLp.ext
  rintro ⟨r, d⟩
  rw [compress_apply]
  unfold recordingOracle
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Ne.symm hr']) (by simp)]
  simp only [if_true]
  have hs := sum_agree d r.1.1 (fun d' => recordingCell N r.1.2 (d r.1.1) (d' r.1.1) *
    compress M N W v (r, d'))
  simp only at hs
  rw [hs]
  simp only [Function.update_self, compress_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have e1 : ∀ c, recordingCell N r.1.2 (d r.1.1) c *
      ((∏ x, compressCell N (Function.update d r.1.1 c x) (f x)) * v (r, f)) =
      (recordingCell N r.1.2 (d r.1.1) c * compressCell N c (f r.1.1)) *
        ((∏ x ∈ Finset.univ.erase r.1.1, compressCell N (d x) (f x)) * v (r, f)) := by
    intro c
    rw [prod_split (compressCell N) d f r.1.1 c]
    ring
  rw [Finset.sum_congr rfl fun c _ => e1 c, ← Finset.sum_mul, recording_compress_entry]
  rw [← Finset.mul_prod_erase Finset.univ (fun x => compressCell N (d x) (f x))
    (Finset.mem_univ r.1.1)]
  ring

lemma mat_one' {ι : Type} [Fintype ι] {_ : DecidableEq ι} (v : H ι) :
    mat (1 : Matrix ι ι ℂ) v = v := by
  apply PiLp.ext; intro i
  rw [mat_apply']
  simp [Matrix.one_apply]

lemma mat_diag' {ι : Type} [Fintype ι] {_ : DecidableEq ι} (g : ι → ℂ) (v : H ι) (i : ι) :
    mat (Matrix.diagonal g) v i = g i * v i := by
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

lemma sqrt_pow_N (N M : ℕ) : Real.sqrt ((N : ℝ) ^ M) = (Real.sqrt N) ^ M := by
  rw [show ((N : ℝ)) ^ M = ((Real.sqrt N) ^ 2) ^ M by rw [Real.sq_sqrt (Nat.cast_nonneg N)],
    ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

lemma swap_symm (N : ℕ) [NeZero N] (a b : Option (ZMod N)) : swapCell N a b = swapCell N b a := by
  unfold swapCell
  by_cases h : a = b
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma cc_col_orth (N : ℕ) [NeZero N] (y y' : ZMod N) :
    ∑ a, compressCell N a y * compressCell N a y' = if y = y' then 1 else 0 := by
  have h := congrFun (congrFun (swap_sq N) (some y)) (some y')
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [compressCell]
  rw [show (∑ a, swapCell N a (some y) * swapCell N a (some y')) =
      ∑ a, swapCell N (some y) a * swapCell N a (some y') from
    Finset.sum_congr rfl fun a _ => by rw [swap_symm N a (some y)], h]
  simp

lemma cc_sum_some (N : ℕ) [NeZero N] (v : ZMod N) : ∑ z, compressCell N (some z) v = 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [compressCell, swap_some_some, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp; ring

lemma cc_star (N : ℕ) [NeZero N] (a : Option (ZMod N)) (y : ZMod N) :
    star (compressCell N a y) = compressCell N a y := by
  rcases a with _ | z
  · simp only [compressCell, swap_none_some]
    rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  · simp only [compressCell, swap_some_some]
    split_ifs <;> simp [Complex.star_def, map_sub, map_div₀]

/-- The product compression amplitudes. -/
noncomputable def Cp {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) : ℂ :=
  ∏ x, compressCell N (d x) (f x)

lemma cp_orth {M N : ℕ} [NeZero N] (f f' : Input M N) :
    ∑ d : DB M N, Cp f d * Cp f' d = if f = f' then 1 else 0 := by
  unfold Cp
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x a => compressCell N a (f x) * compressCell N a (f' x))]
  simp_rw [cc_col_orth]
  by_cases h : f = f'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ f' x := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

lemma cp_balance {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) (x : Fin M) :
    ∑ z : ZMod N, Cp f (Function.update d x (some z)) = 0 := by
  unfold Cp
  simp_rw [prod_split (fun a b => compressCell N a b) d f x]
  rw [← Finset.sum_mul, cc_sum_some, zero_mul]

lemma cp_star {M N : ℕ} [NeZero N] (f : Input M N) (d : DB M N) : star (Cp f d) = Cp f d := by
  unfold Cp
  rw [star_prod]
  exact Finset.prod_congr rfl fun x _ => cc_star N _ _

/-- Overwrite two cells. -/
def upd2 {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ : Option (ZMod N)) : DB M N :=
  Function.update (Function.update d x₁ a₁) x₂ a₂

lemma upd2_apply {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ : Option (ZMod N)) (x : Fin M) :
    upd2 x₁ x₂ d a₁ a₂ x = if x = x₂ then a₂ else if x = x₁ then a₁ else d x := by
  unfold upd2
  simp only [Function.update_apply]

lemma upd2_upd2 {M N : ℕ} (x₁ x₂ : Fin M) (d : DB M N) (a₁ a₂ b₁ b₂ : Option (ZMod N)) :
    upd2 x₁ x₂ (upd2 x₁ x₂ d a₁ a₂) b₁ b₂ = upd2 x₁ x₂ d b₁ b₂ := by
  funext x
  simp only [upd2_apply]
  split_ifs <;> rfl

lemma split2 {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (hne : x₁ ≠ x₂) {β : Type} [AddCommMonoid β]
    (F : DB M N → β) :
    ∑ d, F d = ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none),
      ∑ a₁, ∑ a₂, F (upd2 x₁ x₂ d0 a₁ a₂) := by
  classical
  set s := Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none) with hs
  have e : (∑ d0 ∈ s, ∑ a₁, ∑ a₂, F (upd2 x₁ x₂ d0 a₁ a₂)) =
      ∑ q ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), F (upd2 x₁ x₂ q.1 q.2.1 q.2.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [Finset.sum_product]
  rw [e]
  refine Finset.sum_nbij' (fun d => (upd2 x₁ x₂ d none none, d x₁, d x₂))
    (fun q => upd2 x₁ x₂ q.1 q.2.1 q.2.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    simp only [hs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      upd2_apply, if_true, if_neg hne]
  · intro q _; exact Finset.mem_univ _
  · intro d _
    funext x
    simp only [upd2_apply]
    split_ifs with h1 h2 <;> simp_all
  · rintro ⟨d0, a₁, a₂⟩ hq
    simp only [hs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hq
    simp only [upd2_upd2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext x
      simp only [upd2_apply]
      split_ifs with h1 h2
      · subst h1; exact hq.2.symm
      · subst h2; exact hq.1.symm
      · rfl
    · simp [upd2_apply, hne]
    · simp [upd2_apply]
  · intro d _
    congr 1
    funext x
    simp only [upd2_apply]
    split_ifs with h1 h2 <;> simp_all

section Core

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

noncomputable def eta (ξ : DB M N → ℂ) (d : DB M N) : ℂ :=
  ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * ξ (upd2 x₁ x₂ d a₁ a₂)

noncomputable def zeta (ξ : DB M N → ℂ) (d : DB M N) : ℂ :=
  compressCell N (d x₁) y * compressCell N (d x₂) y * eta x₁ x₂ y ξ d

noncomputable def CpR (f : Input M N) (d : DB M N) : ℂ :=
  ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (d x) (f x)

lemma eta_upd2 (ξ : DB M N → ℂ) (d : DB M N) (b₁ b₂ : Option (ZMod N)) :
    eta x₁ x₂ y ξ (upd2 x₁ x₂ d b₁ b₂) = eta x₁ x₂ y ξ d := by
  unfold eta
  simp_rw [upd2_upd2]

lemma cp_upd2 (hne : x₁ ≠ x₂) (f : Input M N) (d : DB M N) (a₁ a₂ : Option (ZMod N)) :
    Cp f (upd2 x₁ x₂ d a₁ a₂) =
      compressCell N a₁ (f x₁) * compressCell N a₂ (f x₂) * CpR x₁ x₂ f d := by
  unfold Cp CpR
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₂),
    ← Finset.mul_prod_erase (Finset.univ.erase x₂) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x₁⟩)]
  have h2 : upd2 x₁ x₂ d a₁ a₂ x₂ = a₂ := by simp [upd2_apply]
  have h1 : upd2 x₁ x₂ d a₁ a₂ x₁ = a₁ := by simp [upd2_apply, hne]
  rw [h1, h2]
  have hrest : ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (upd2 x₁ x₂ d a₁ a₂ x) (f x) =
      ∏ x ∈ (Finset.univ.erase x₂).erase x₁, compressCell N (d x) (f x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx1 : x ≠ x₁ := Finset.ne_of_mem_erase hx
    have hx2 : x ≠ x₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp [upd2_apply, hx1, hx2]
  rw [hrest]; ring

lemma cc_sq_sum (y : ZMod N) : ∑ a, compressCell N a y * compressCell N a y = 1 := by
  rw [cc_col_orth]; simp

lemma core_eq (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ) (f : Input M N) (hf1 : f x₁ = y) (hf2 : f x₂ = y) :
    ∑ d, Cp f d * ξ d = ∑ d, Cp f d * zeta x₁ x₂ y ξ d := by
  rw [split2 x₁ x₂ hne, split2 x₁ x₂ hne]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  simp_rw [cp_upd2 x₁ x₂ hne, hf1, hf2]
  unfold zeta
  have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
  have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
  simp_rw [hx1, hx2, eta_upd2]
  have lhs : ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
      ξ (upd2 x₁ x₂ d0 a₁ a₂) = CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0 := by
    unfold eta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    ring
  have rhs : ∑ a₁, ∑ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
      (compressCell N a₁ y * compressCell N a₂ y * eta x₁ x₂ y ξ d0) =
        CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0 := by
    have e : ∀ a₁ a₂, compressCell N a₁ y * compressCell N a₂ y * CpR x₁ x₂ f d0 *
        (compressCell N a₁ y * compressCell N a₂ y * eta x₁ x₂ y ξ d0) =
          (compressCell N a₁ y * compressCell N a₁ y) * ((compressCell N a₂ y * compressCell N a₂ y) *
            (CpR x₁ x₂ f d0 * eta x₁ x₂ y ξ d0)) := fun a₁ a₂ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, cc_sq_sum, one_mul]
  rw [lhs, rhs]

end Core

lemma bessel_cp {M N : ℕ} [NeZero N] (ζ : DB M N → ℂ) :
    ∑ f : Input M N, ‖∑ d, Cp f d * ζ d‖ ^ 2 ≤ ∑ d, ‖ζ d‖ ^ 2 := by
  classical
  let v : Input M N → H (DB M N) := fun f => WithLp.toLp 2 (fun d => Cp f d)
  have hinner : ∀ f (w : H (DB M N)), inner ℂ (v f) w = ∑ d, Cp f d * w d := by
    intro f w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [v, RCLike.inner_apply]
    rw [mul_comm, ← Complex.star_def, cp_star]
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro f f'
    rw [hinner]
    simp only [v, WithLp.ofLp_toLp]
    exact cp_orth f f'
  have h := hon.sum_inner_products_le (s := Finset.univ) (x := (WithLp.toLp 2 ζ : H (DB M N)))
  simp only [hinner, WithLp.ofLp_toLp] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa using h

lemma cc_norm_sq_sum {N : ℕ} [NeZero N] (y : ZMod N) : ∑ a, ‖compressCell N a y‖ ^ 2 = 1 := by
  have h : ∀ a, (((‖compressCell N a y‖ ^ 2 : ℝ)) : ℂ) = compressCell N a y * compressCell N a y := by
    intro a
    push_cast
    rw [← Complex.mul_conj', ← Complex.star_def, cc_star]
  have hc : (((∑ a, ‖compressCell N a y‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    push_cast
    simp_rw [← Complex.ofReal_pow]
    simp_rw [h]
    exact cc_sq_sum y
  exact_mod_cast hc

lemma zeta_norm {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N) (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ) :
    ∑ d, ‖zeta x₁ x₂ y ξ d‖ ^ 2 =
      ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none),
        ‖eta x₁ x₂ y ξ d0‖ ^ 2 := by
  rw [split2 x₁ x₂ hne]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  unfold zeta
  have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
  have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
  simp_rw [hx1, hx2, eta_upd2, norm_mul, mul_pow]
  have e : ∀ a₁ a₂, ‖compressCell N a₁ y‖ ^ 2 * ‖compressCell N a₂ y‖ ^ 2 * ‖eta x₁ x₂ y ξ d0‖ ^ 2 =
      ‖compressCell N a₁ y‖ ^ 2 * (‖compressCell N a₂ y‖ ^ 2 * ‖eta x₁ x₂ y ξ d0‖ ^ 2) :=
    fun a₁ a₂ => by ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, cc_norm_sq_sum, one_mul]

lemma balanced_bound {N : ℕ} [NeZero N] (v : ZMod N → ℂ) (hv : ∑ z, v z = 0) (y : ZMod N) :
    (N : ℝ) * ‖v y‖ ^ 2 ≤ ((N : ℝ) - 1) * ∑ z, ‖v z‖ ^ 2 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ y)
  rw [hv] at hsplit
  have h1 : v y = -∑ z ∈ Finset.univ.erase y, v z := by linear_combination hsplit
  have h2 : ‖v y‖ ≤ ∑ z ∈ Finset.univ.erase y, ‖v z‖ := by
    rw [h1, norm_neg]; exact norm_sum_le _ _
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase y) (f := fun z => ‖v z‖)
  have hcard : ((Finset.univ.erase y).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, ZMod.card]
    have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    push_cast [this]; ring
  have hS := Finset.add_sum_erase Finset.univ (fun z => ‖v z‖ ^ 2) (Finset.mem_univ y)
  have h4 : ‖v y‖ ^ 2 ≤ ((N : ℝ) - 1) * (∑ z, ‖v z‖ ^ 2 - ‖v y‖ ^ 2) := by
    have hy0 : 0 ≤ ‖v y‖ := norm_nonneg _
    calc ‖v y‖ ^ 2 ≤ (∑ z ∈ Finset.univ.erase y, ‖v z‖) ^ 2 := by gcongr
      _ ≤ ((Finset.univ.erase y).card : ℝ) * ∑ z ∈ Finset.univ.erase y, ‖v z‖ ^ 2 := by
          exact_mod_cast h3
      _ = ((N : ℝ) - 1) * (∑ z, ‖v z‖ ^ 2 - ‖v y‖ ^ 2) := by
          rw [hcard, ← hS]; ring
  nlinarith [h4]

lemma real_ineq (t A B C P Q : ℝ) (ht : 1 ≤ t ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hBP : t ^ 2 * B ^ 2 ≤ (t ^ 2 - 1) * P)
    (hCQ : t ^ 2 * C ^ 2 ≤ (t ^ 2 - 1) * Q) :
    (A + t * (B + C)) ^ 2 ≤ 2 * t ^ 2 * (A ^ 2 + P + Q) := by
  rcases eq_or_lt_of_le ht with h1 | h1
  · have hB0 : B = 0 := by
      rw [← h1, sub_self, zero_mul] at hBP
      nlinarith [sq_nonneg B]
    have hC0 : C = 0 := by
      rw [← h1, sub_self, zero_mul] at hCQ
      nlinarith [sq_nonneg C]
    subst hB0; subst hC0
    rw [← h1]; nlinarith
  · have hpos : 0 < t ^ 2 - 1 := by linarith
    have key : (t ^ 2 - 1) * (A + t * (B + C)) ^ 2 ≤ (t ^ 2 - 1) * (t ^ 2 * A ^ 2 + 2 * t ^ 2 * (P + Q)) := by
      have sos : 0 ≤ ((t ^ 2 - 1) * A - t * (B + C)) ^ 2 := sq_nonneg _
      have hY : (B + C) ^ 2 ≤ 2 * (B ^ 2 + C ^ 2) := by nlinarith [sq_nonneg (B - C)]
      have hY2 : t ^ 4 * (B + C) ^ 2 ≤ 2 * t ^ 2 * (t ^ 2 - 1) * (P + Q) := by
        have : t ^ 4 * (B + C) ^ 2 ≤ t ^ 4 * (2 * (B ^ 2 + C ^ 2)) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
        nlinarith [hBP, hCQ]
      nlinarith [sos, hY2]
    have := le_of_mul_le_mul_left key hpos
    nlinarith [sq_nonneg A, this]

section Core2

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma eta_formula (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) (d0 : DB M N) :
    eta x₁ x₂ y ξ d0 = ξ (upd2 x₁ x₂ d0 (some y) (some y)) +
      ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ) +
      (ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
        ((Real.sqrt N : ℝ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  set ξ' : Option (ZMod N) → Option (ZMod N) → ℂ := fun a₁ a₂ => ξ (upd2 x₁ x₂ d0 a₁ a₂) with hξ'
  have B2 : ∀ a₁, ∑ z : ZMod N, ξ' a₁ (some z) = 0 := fun a₁ => hbal x₂ (Function.update d0 x₁ a₁)
  have B1 : ∀ a₂, ∑ z : ZMod N, ξ' (some z) a₂ = 0 := by
    intro a₂
    have := hbal x₁ (Function.update d0 x₂ a₂)
    simp only [hξ', upd2]
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_comm hne]
  have inner : ∀ a₁, ∑ a₂, compressCell N a₂ y * ξ' a₁ a₂ =
      ξ' a₁ none / ((Real.sqrt N : ℝ) : ℂ) + ξ' a₁ (some y) := by
    intro a₁
    rw [Fintype.sum_option]
    simp only [compressCell, swap_none_some, swap_some_some, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, B2]
    field_simp
    ring
  have outer : ∑ a₁, compressCell N a₁ y *
      (ξ' a₁ none / ((Real.sqrt N : ℝ) : ℂ) + ξ' a₁ (some y)) =
      (ξ' none none / ((Real.sqrt N : ℝ) : ℂ) + ξ' none (some y)) / ((Real.sqrt N : ℝ) : ℂ) +
        (ξ' (some y) none / ((Real.sqrt N : ℝ) : ℂ) + ξ' (some y) (some y)) := by
    rw [Fintype.sum_option]
    simp only [compressCell, swap_none_some, swap_some_some, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hz : ∑ z : ZMod N, 1 / (N : ℂ) * (ξ' (some z) none / ((Real.sqrt N : ℝ) : ℂ) +
        ξ' (some z) (some y)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, B1, B1]; simp
    rw [hz]
    field_simp
    ring
  have e : eta x₁ x₂ y ξ d0 = ∑ a₁, compressCell N a₁ y * ∑ a₂, compressCell N a₂ y * ξ' a₁ a₂ := by
    unfold eta
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [hξ']; ring
  rw [e]
  simp_rw [inner]
  rw [outer]
  simp only [hξ']
  rw [show (N : ℂ) = ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) from hs.symm]
  field_simp
  ring

end Core2

section Core3

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma eta_bound (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) (d0 : DB M N) :
    ‖eta x₁ x₂ y ξ d0‖ ≤ ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ +
      Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set t := Real.sqrt (N : ℝ) with ht
  have ht2 : t ^ 2 = N := Real.sq_sqrt hNpos.le
  have htpos : 0 < t := Real.sqrt_pos.mpr hNpos
  have B2 : ∀ a₁, ∑ z : ZMod N, ξ (upd2 x₁ x₂ d0 a₁ (some z)) = 0 :=
    fun a₁ => hbal x₂ (Function.update d0 x₁ a₁)
  have B1 : ∀ a₂, ∑ z : ZMod N, ξ (upd2 x₁ x₂ d0 (some z) a₂) = 0 := by
    intro a₂
    have := hbal x₁ (Function.update d0 x₂ a₂)
    simp only [upd2]
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Function.update_comm hne]
  set A := ‖ξ (upd2 x₁ x₂ d0 none none)‖ with hA
  set B := ‖ξ (upd2 x₁ x₂ d0 none (some y))‖ with hB
  set C := ‖ξ (upd2 x₁ x₂ d0 (some y) none)‖ with hC
  set P := ∑ z : ZMod N, ‖ξ (upd2 x₁ x₂ d0 none (some z))‖ ^ 2 with hP
  set Q := ∑ z : ZMod N, ‖ξ (upd2 x₁ x₂ d0 (some z) none)‖ ^ 2 with hQ
  set Wt := ∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2 with hWt
  have hBP : t ^ 2 * B ^ 2 ≤ (t ^ 2 - 1) * P := by
    rw [ht2]
    exact balanced_bound (fun z => ξ (upd2 x₁ x₂ d0 none (some z))) (B2 none) y
  have hCQ : t ^ 2 * C ^ 2 ≤ (t ^ 2 - 1) * Q := by
    rw [ht2]
    exact balanced_bound (fun z => ξ (upd2 x₁ x₂ d0 (some z) none)) (B1 none) y
  have hW : A ^ 2 + P + Q ≤ Wt := by
    rw [hWt, Fintype.sum_option, Fintype.sum_option]
    have hQle : Q ≤ ∑ z : ZMod N, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 (some z) a₂)‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Fintype.sum_option]
      have : 0 ≤ ∑ z' : ZMod N, ‖ξ (upd2 x₁ x₂ d0 (some z) (some z'))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  have hRI := real_ineq t A B C P Q (by rw [ht2]; exact hN1) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hP0 hQ0 hBP hCQ
  -- the triangle inequality
  rw [eta_formula x₁ x₂ y hne ξ hbal d0]
  have htri : ‖ξ (upd2 x₁ x₂ d0 (some y) (some y)) + ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ) +
      (ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) / ((t : ℝ) : ℂ)‖ ≤
      ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ + (A / t ^ 2 + (B + C) / t) := by
    have e1 : ‖ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ)‖ = A / t ^ 2 := by
      rw [norm_div, Complex.norm_natCast, ht2]
    have e2 : ‖(ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
        ((t : ℝ) : ℂ)‖ ≤ (B + C) / t := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) htpos.le
    calc _ ≤ ‖ξ (upd2 x₁ x₂ d0 (some y) (some y)) + ξ (upd2 x₁ x₂ d0 none none) / (N : ℂ)‖ +
          ‖(ξ (upd2 x₁ x₂ d0 none (some y)) + ξ (upd2 x₁ x₂ d0 (some y) none)) /
            ((t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ + A / t ^ 2) + (B + C) / t := by
          gcongr
          · exact (norm_add_le _ _).trans (by rw [e1])
      _ = _ := by ring
  refine htri.trans ?_
  gcongr
  -- A/t² + (B+C)/t ≤ √(2/N) √Wt
  have hL0 : 0 ≤ A / t ^ 2 + (B + C) / t := by positivity
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have e : A / t ^ 2 + (B + C) / t = (A + t * (B + C)) / t ^ 2 := by
    field_simp
  rw [e, div_pow, ← ht2]
  rw [div_le_iff₀ (by positivity)]
  have h4 : (t ^ 2) ^ 2 = t ^ 2 * t ^ 2 := by ring
  calc (A + t * (B + C)) ^ 2 ≤ 2 * t ^ 2 * (A ^ 2 + P + Q) := hRI
    _ ≤ 2 * t ^ 2 * Wt := by gcongr
    _ = 2 / t ^ 2 * Wt * (t ^ 2) ^ 2 := by field_simp

end Core3

lemma mink {α : Type} (s : Finset α) (u p q : α → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hup : ∀ i ∈ s, u i ≤ p i + q i) :
    ∑ i ∈ s, u i ^ 2 ≤ (Real.sqrt (∑ i ∈ s, p i ^ 2) + Real.sqrt (∑ i ∈ s, q i ^ 2)) ^ 2 := by
  have hp2 : 0 ≤ ∑ i ∈ s, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq2 : 0 ≤ ∑ i ∈ s, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s p q
  calc ∑ i ∈ s, u i ^ 2 ≤ ∑ i ∈ s, (p i + q i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact pow_le_pow_left₀ (hu i hi) (hup i hi) 2
    _ = ∑ i ∈ s, p i ^ 2 + 2 * ∑ i ∈ s, p i * q i + ∑ i ∈ s, q i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ ∑ i ∈ s, p i ^ 2 + 2 * (Real.sqrt (∑ i ∈ s, p i ^ 2) * Real.sqrt (∑ i ∈ s, q i ^ 2)) +
        ∑ i ∈ s, q i ^ 2 := by linarith
    _ = _ := by
        rw [add_sq, Real.sq_sqrt hp2, Real.sq_sqrt hq2]; ring

section Core4

variable {M N : ℕ} [NeZero N] (x₁ x₂ : Fin M) (y : ZMod N)

lemma core (hne : x₁ ≠ x₂) (ξ : DB M N → ℂ)
    (hbal : ∀ x d, ∑ z : ZMod N, ξ (Function.update d x (some z)) = 0) :
    ∑ f : Input M N, (if f x₁ = y ∧ f x₂ = y then ‖∑ d, Cp f d * ξ d‖ ^ 2 else 0) ≤
      (Real.sqrt (∑ d : DB M N, if d x₁ = some y ∧ d x₂ = some y then ‖ξ d‖ ^ 2 else 0) +
        Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ d, ‖ξ d‖ ^ 2)) ^ 2 := by
  classical
  set D00 := Finset.univ.filter (fun d : DB M N => d x₁ = none ∧ d x₂ = none) with hD00
  have h1 : ∑ f : Input M N, (if f x₁ = y ∧ f x₂ = y then ‖∑ d, Cp f d * ξ d‖ ^ 2 else 0) ≤
      ∑ f : Input M N, ‖∑ d, Cp f d * zeta x₁ x₂ y ξ d‖ ^ 2 := by
    refine Finset.sum_le_sum fun f _ => ?_
    split_ifs with h
    · rw [core_eq x₁ x₂ y hne ξ f h.1 h.2]
    · positivity
  have h2 := bessel_cp (zeta x₁ x₂ y ξ)
  rw [zeta_norm x₁ x₂ y hne] at h2
  have h3 := mink D00 (fun d0 => ‖eta x₁ x₂ y ξ d0‖)
    (fun d0 => ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖)
    (fun d0 => Real.sqrt (2 / (N : ℝ)) * Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2))
    (fun _ _ => norm_nonneg _) (fun d0 _ => eta_bound x₁ x₂ y hne ξ hbal d0)
  have e1 : ∑ d0 ∈ D00, ‖ξ (upd2 x₁ x₂ d0 (some y) (some y))‖ ^ 2 =
      ∑ d : DB M N, if d x₁ = some y ∧ d x₂ = some y then ‖ξ d‖ ^ 2 else 0 := by
    rw [split2 x₁ x₂ hne]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    have hx1 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₁ = a₁ := fun a₁ a₂ => by simp [upd2_apply, hne]
    have hx2 : ∀ a₁ a₂, upd2 x₁ x₂ d0 a₁ a₂ x₂ = a₂ := fun a₁ a₂ => by simp [upd2_apply]
    simp_rw [hx1, hx2, ite_and]
    simp
  have e2 : ∑ d0 ∈ D00, (Real.sqrt (2 / (N : ℝ)) *
      Real.sqrt (∑ a₁, ∑ a₂, ‖ξ (upd2 x₁ x₂ d0 a₁ a₂)‖ ^ 2)) ^ 2 =
      2 / (N : ℝ) * ∑ d, ‖ξ d‖ ^ 2 := by
    rw [split2 x₁ x₂ hne (fun d => ‖ξ d‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [e1, e2, Real.sqrt_mul (by positivity)] at h3
  exact h1.trans (h2.trans h3)

end Core4

lemma iso_sum {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : star U * U = 1) (v : ι → ℂ) :
    ∑ i, ‖∑ j, U i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  classical
  have key : ((∑ i, ‖∑ j, U i j * v j‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hS : ∀ j k : ι, ∑ i, U i j * v j * ((starRingEnd ℂ) (U i k) * (starRingEnd ℂ) (v k)) =
        v j * (starRingEnd ℂ) (v k) * (star U * U) k j := by
      intro j k
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.star_apply, Complex.star_def]
      ring
    have : ∀ j, ∑ i, ∑ k, U i j * v j * ((starRingEnd ℂ) (U i k) * (starRingEnd ℂ) (v k)) =
        v j * (starRingEnd ℂ) (v j) := by
      intro j
      rw [Finset.sum_comm]
      simp_rw [hS, hU, Matrix.one_apply]
      simp
    simp_rw [this]
  exact_mod_cast key

open Classical in
lemma mask_apply' {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) (a : ι) :
    mask p v a = if p a then v a else 0 := by
  unfold mask
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

open Classical in
lemma norm_sq_mask {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) :
    ‖mask p v‖ ^ 2 = ∑ a, (if p a then ‖v a‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mask_apply']
  split_ifs <;> simp

lemma oracle_unitary (M N : ℕ) (W : Type) [Fintype W] [DecidableEq W] [NeZero N] (f : Input M N) :
    star (Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ)) *
      Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) = 1 := by
  set O := Matrix.kronecker (QAlgorithms.xorOracle f) (1 : Matrix W W ℂ) with hOdef
  set F := fourierReg M N W
  set D := Matrix.diagonal (fun r : Reg M N W => phase r.1.2 (f r.1.1)) with hD
  have hF : F * star F = 1 := fourierReg_unitary M N W
  have hF' : star F * F = 1 := mul_eq_one_comm.mp hF
  have hO : star F * O * F = D := fourier_oracle M N W f
  have hO2 : O = F * D * star F := by
    rw [← hO]
    simp only [Matrix.mul_assoc]
    rw [hF, Matrix.mul_one, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hDD : star D * D = 1 := by
    rw [hD, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    simp only [Pi.star_apply, phase]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow,
      omega_norm, one_pow, one_pow]
    simp
  rw [hO2, star_mul, star_mul, star_star]
  have e : F * (star D * star F) * (F * D * star F) = F * (star D * (star F * F) * D) * star F := by
    simp only [Matrix.mul_assoc]
  rw [e, hF', Matrix.mul_one, hDD, Matrix.mul_one, hF]

lemma act_norm_sq {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : star U * U = 1)
    (ψ : EuclideanSpace ℂ ι) :
    ∑ i, ‖QAlgorithms.act U ψ i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  simp only [QAlgorithms.act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  exact iso_sum U hU _

lemma state_norm_sq {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (A : Alg M N T W) (f : Input M N) (t : Fin (T+1)) :
    ∑ r, ‖computationalState A f t r‖ ^ 2 = 1 := by
  induction t using Fin.induction with
  | zero =>
    simp only [computationalState, QAlgorithms.QueryAlg.stateAt, Fin.induction_zero]
    rw [act_norm_sq _ (Matrix.mem_unitaryGroup_iff'.mp (A.U 0).2), ← EuclideanSpace.norm_sq_eq,
      A.start_unit, one_pow]
  | succ i ih =>
    have hstep : A.stateAt (QAlgorithms.xorOracle f) i.succ =
        QAlgorithms.act (A.U i.succ : Matrix _ _ ℂ)
          (QAlgorithms.act (Matrix.kronecker (QAlgorithms.xorOracle f) 1)
            (A.stateAt (QAlgorithms.xorOracle f) i.castSucc)) := by
      simp only [QAlgorithms.QueryAlg.stateAt, Fin.induction_succ]
    simp only [computationalState] at ih ⊢
    rw [hstep, act_norm_sq _ (Matrix.mem_unitaryGroup_iff'.mp (A.U i.succ).2),
      act_norm_sq _ (oracle_unitary M N W f), ih]

lemma cp_iso {M N : ℕ} [NeZero N] (c : Input M N → ℂ) :
    ∑ d : DB M N, ‖∑ f, Cp f d * c f‖ ^ 2 = ∑ f, ‖c f‖ ^ 2 := by
  classical
  have key : ((∑ d : DB M N, ‖∑ f, Cp f d * c f‖ ^ 2 : ℝ) : ℂ) = ((∑ f, ‖c f‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ f, ∑ d : DB M N, ∑ f', Cp f d * c f * ((starRingEnd ℂ) (Cp f' d) * (starRingEnd ℂ) (c f')) =
        c f * (starRingEnd ℂ) (c f) := by
      intro f
      rw [Finset.sum_comm]
      have hS : ∀ f', ∑ d : DB M N, Cp f d * c f * ((starRingEnd ℂ) (Cp f' d) * (starRingEnd ℂ) (c f')) =
          c f * (starRingEnd ℂ) (c f') * (if f = f' then 1 else 0) := by
        intro f'
        rw [← cp_orth f f', Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Complex.star_def, cp_star]
        ring
      simp_rw [hS]
      simp
    simp_rw [this]
  exact_mod_cast key

end L36



open scoped Matrix

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem c417_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem c417_adj {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) :
    (mat m).adjoint = mat m.conjTranspose := by
  unfold mat
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

variable {M N : ℕ} [NeZero N]

lemma c417_label_mul (σ τ : Equiv.Perm (ZMod N)) :
    labelMatrix M N (σ * τ) = labelMatrix M N σ * labelMatrix M N τ := by
  ext f g
  simp only [labelMatrix, Matrix.mul_apply, relabel]
  rw [Finset.sum_eq_single (τ ∘ g)]
  · simp only [if_true, mul_one, Equiv.Perm.coe_mul]
    rfl
  · intro h _ hh
    simp [hh]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma c417_label_one : labelMatrix M N 1 = 1 := by
  ext f g
  simp [labelMatrix, relabel, Matrix.one_apply]

lemma c417_label_conj (σ : Equiv.Perm (ZMod N)) :
    (labelMatrix M N σ)ᴴ = labelMatrix M N σ⁻¹ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, labelMatrix]
  have h : (g = relabel σ f) ↔ (f = relabel σ⁻¹ g) := by
    unfold relabel
    constructor
    · rintro rfl
      funext x
      simp
    · rintro rfl
      funext x
      simp
  by_cases hg : g = relabel σ f
  · have h2 := h.mp hg
    rw [if_pos hg, if_pos h2, star_one]
  · have h2 : ¬ f = relabel σ⁻¹ g := fun e => hg (h.mpr e)
    rw [if_neg hg, if_neg h2, star_zero]

lemma c417_label_unitary (σ : Equiv.Perm (ZMod N)) :
    labelMatrix M N σ ∈ Matrix.unitaryGroup (Input M N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, c417_label_conj,
    ← c417_label_mul, inv_mul_cancel, c417_label_one]

noncomputable def c417_pi : Equiv.Perm (ZMod N) →* Matrix.unitaryGroup (Input M N) ℂ where
  toFun σ := ⟨labelMatrix M N σ, c417_label_unitary σ⟩
  map_one' := Subtype.ext c417_label_one
  map_mul' σ τ := Subtype.ext (c417_label_mul σ τ)

variable {W : Type} [Fintype W]

/-- Embedding of the input register at a fixed register value. -/
noncomputable def c417_emb (η : Reg M N W) : H (Input M N) →ₗ[ℂ] H (Reg M N W × Input M N) where
  toFun y := WithLp.toLp 2 (fun a => if a.1 = η then y a.2 else 0)
  map_add' x y := by
    ext a
    simp only [PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext a
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma c417_swap_inv (σ : Equiv.Perm (ZMod N)) (a b : Option (ZMod N)) :
    swapCell N (Option.map σ a) (Option.map σ b) = swapCell N a b := by
  have he : ∀ c : Option (ZMod N), emptyAmplitude (Option.map σ c) = emptyAmplitude c := by
    intro c
    cases c <;> simp [emptyAmplitude]
  have hu : ∀ c : Option (ZMod N), uniformAmplitude (Option.map σ c) = uniformAmplitude c := by
    intro c
    cases c <;> simp [uniformAmplitude]
  have hd : (Option.map σ a = Option.map σ b) ↔ a = b :=
    (Option.map_injective σ.injective).eq_iff
  simp only [swapCell, he, hu]
  by_cases hab : a = b
  · rw [if_pos (hd.mpr hab), if_pos hab]
  · rw [if_neg (fun e => hab (hd.mp e)), if_neg hab]

lemma c417_compress_apply (x : H (Reg M N W × Input M N)) (a : Reg M N W × DB M N) :
    compress M N W x a = ∑ f : Input M N, (∏ i, compressCell N (a.2 i) (f i)) * x (a.1, f) := by
  let Cm : Matrix (Reg M N W × DB M N) (Reg M N W × Input M N) ℂ :=
    fun a b => if a.1 = b.1 then ∏ x, compressCell N (a.2 x) (b.2 x) else 0
  have hC : compress M N W = mat Cm := rfl
  rw [hC, c417_mat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · simp [Cm]
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro f _
    simp only [Cm]
    rw [if_neg (Ne.symm hr), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Compression intertwines the label actions on inputs and on databases. -/
lemma c417_equiv (η : Reg M N W) (σ : Equiv.Perm (ZMod N)) (y : H (Input M N)) :
    databaseAction M N W σ (compress M N W (c417_emb η y)) =
      compress M N W (c417_emb η (mat (labelMatrix M N σ) y)) := by
  ext a
  let Am : Matrix (Reg M N W × DB M N) (Reg M N W × DB M N) ℂ :=
    fun a b => if a.1 = b.1 ∧ a.2 = (fun x => Option.map σ (b.2 x)) then 1 else 0
  have hA : databaseAction M N W σ = mat Am := rfl
  have hid : (⇑σ ∘ ⇑σ.symm : ZMod N → ZMod N) = id := Equiv.self_comp_symm σ
  rw [hA, c417_mat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single (fun x => Option.map σ.symm (a.2 x))]
    · have ha : a.2 = fun x => Option.map σ ((fun x => Option.map σ.symm (a.2 x)) x) := by
        funext x
        simp only [Option.map_map]
        rw [hid]
        simp
      simp only [Am, true_and]
      rw [if_pos ha, one_mul, c417_compress_apply, c417_compress_apply]
      simp only [c417_emb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      by_cases hη : a.1 = η
      · simp only [hη, if_true]
        symm
        rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin M)) σ)]
        apply Finset.sum_congr rfl
        intro f _
        have hef : (Equiv.arrowCongr (Equiv.refl (Fin M)) σ) f = relabel σ f := by
          funext x
          simp [Equiv.arrowCongr_apply, relabel]
        rw [c417_mat_apply]
        have hlab : ∑ g : Input M N, labelMatrix M N σ
            ((Equiv.arrowCongr (Equiv.refl (Fin M)) σ) f) g * y g = y f := by
          rw [Finset.sum_eq_single f]
          · simp only [labelMatrix]
            rw [if_pos hef, one_mul]
          · intro g _ hg
            simp only [labelMatrix]
            rw [if_neg, zero_mul]
            intro e
            apply hg
            funext x
            have := congrFun (hef.symm.trans e) x
            simp only [relabel, Function.comp_apply] at this
            exact σ.injective this.symm
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hlab]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        have h1 : (Equiv.arrowCongr (Equiv.refl (Fin M)) σ) f i = σ (f i) := by
          simp [Equiv.arrowCongr_apply]
        rw [h1]
        have := c417_swap_inv σ (Option.map σ.symm (a.2 i)) (some (f i))
        simp only [Option.map_map, Option.map_some] at this
        rw [hid] at this
        simp only [Option.map_id, id] at this
        simp only [compressCell]
        exact this
      · simp [hη]
    · intro b _ hb
      simp only [Am]
      rw [if_neg, zero_mul]
      rintro ⟨-, hb2⟩
      apply hb
      funext x
      rw [hb2]
      simp only [Option.map_map]
      rw [show (⇑σ.symm ∘ ⇑σ : ZMod N → ZMod N) = id from Equiv.symm_comp_self σ]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro b _
    simp only [Am]
    rw [if_neg (fun h => hr h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h


lemma c417_mask_apply {ι : Type} [Fintype ι] (p : ι → Prop) (φ : H ι) (i : ι) :
    (mask p φ) i = if p i then φ i else 0 := by
  simp [mask, mat, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

lemma c417_basisProj (J : H (Reg M N W × Input M N)) (η : Reg M N W) :
    basisProjection η (compress M N W J) =
      compress M N W (c417_emb η (WithLp.toLp 2 (fun f : Input M N => J (η, f)))) := by
  ext a
  unfold basisProjection
  rw [c417_mask_apply, c417_compress_apply, c417_compress_apply]
  simp only [c417_emb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  by_cases hη : a.1 = η
  · simp only [hη, if_true]
  · simp [hη]

lemma c417_orbit_le (J : H (Reg M N W × Input M N)) (η : Reg M N W) :
    Module.finrank ℂ (orbitSpan (fun σ => (databaseAction M N W σ).toLinearMap)
      (basisProjection η (compress M N W J))) ≤
    Module.finrank ℂ (orbitSpan (fun σ : Equiv.Perm (ZMod N) =>
      (mat (labelMatrix M N σ)).toLinearMap) (WithLp.toLp 2 (fun f : Input M N => J (η, f)))) := by
  rw [c417_basisProj]
  set β : H (Input M N) := WithLp.toLp 2 (fun f : Input M N => J (η, f))
  let Φ : H (Input M N) →ₗ[ℂ] H (Reg M N W × DB M N) :=
    (compress M N W).toLinearMap ∘ₗ c417_emb η
  have hspan : orbitSpan (fun σ => (databaseAction M N W σ).toLinearMap) (Φ β) =
      Submodule.map Φ (orbitSpan (fun σ : Equiv.Perm (ZMod N) =>
        (mat (labelMatrix M N σ)).toLinearMap) β) := by
    unfold orbitSpan
    rw [Submodule.map_span, ← Set.range_comp]
    have hfun : (fun σ : Equiv.Perm (ZMod N) => (databaseAction M N W σ).toLinearMap (Φ β)) =
        (⇑Φ ∘ fun σ : Equiv.Perm (ZMod N) => (mat (labelMatrix M N σ)).toLinearMap β) := by
      funext σ
      exact c417_equiv η σ β
    rw [hfun]
  have := hspan
  simp only [Φ, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply] at this
  rw [this]
  exact Submodule.finrank_map_le _ _

/-- The reduced density matrix is Hermitian. -/
lemma c417_reduced_herm {B I : Type} [Fintype B] [Fintype I] (ψ : H (B × I)) :
    (reduced ψ)ᴴ = reduced ψ := by
  ext f g
  simp only [Matrix.conjTranspose_apply, reduced, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro b _
  simp only [RCLike.star_def, Complex.conj_conj]
  ring

/-- Each slice of a purification lies in the range of its reduced density matrix. -/
lemma c417_range {B I : Type} [Fintype B] [Fintype I] [DecidableEq I] (ψ : H (B × I)) (η : B) :
    WithLp.toLp 2 (fun f : I => ψ (η, f)) ∈ (mat (reduced ψ)).toLinearMap.range := by
  set T := mat (reduced ψ) with hT
  have hTadj : T.adjoint = T := by rw [hT, c417_adj, c417_reduced_herm]
  have hker : (LinearMap.ker T.toLinearMap)ᗮ = LinearMap.range T.toLinearMap := by
    have h1 := ContinuousLinearMap.orthogonal_ker T
    rw [hTadj, (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at h1
    exact h1
  have hmem : WithLp.toLp 2 (fun f : I => ψ (η, f)) ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    -- `⟪w, T w⟫ = Σ_b |⟪w, ψ_b⟫|²`
    set Y : B → ℂ := fun b => ∑ f, ψ (b, f) * star (w f) with hY
    have hTw : inner ℂ w (T w) = ∑ b, Y b * star (Y b) := by
      calc inner ℂ w (T w)
          = ∑ f, ∑ g, ∑ b, ψ (b, f) * (starRingEnd ℂ) (ψ (b, g)) * w g * star (w f) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, Pi.star_apply, hT, c417_mat_apply, reduced, Finset.sum_mul]
        _ = ∑ f, ∑ b, ∑ g, ψ (b, f) * (starRingEnd ℂ) (ψ (b, g)) * w g * star (w f) :=
            Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
        _ = ∑ b, ∑ f, ∑ g, ψ (b, f) * (starRingEnd ℂ) (ψ (b, g)) * w g * star (w f) :=
            Finset.sum_comm
        _ = ∑ b, Y b * star (Y b) := by
            apply Finset.sum_congr rfl
            intro b _
            simp only [hY, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro g _
            apply Finset.sum_congr rfl
            intro f _
            simp only [RCLike.star_def]
            ring
    have hw' : T w = 0 := hw
    rw [hw', inner_zero_right] at hTw
    have hY0 : ∀ b, Y b = 0 := by
      have hsum : ∑ b, ((‖Y b‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [hTw]
        apply Finset.sum_congr rfl
        intro b _
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsum' : ∑ b, ‖Y b‖ ^ 2 = 0 := by exact_mod_cast hsum
      intro b
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖Y b‖)).mp hsum' b
        (Finset.mem_univ _)
      simpa using this
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, WithLp.ofLp_toLp]
    exact hY0 η
  rw [hker] at hmem
  exact hmem


section Helpers417

open scoped ComplexConjugate

variable {W : Type} [Fintype W]

lemma c417_recO_apply (φ : H (Reg M N W × DB M N)) (r : Reg M N W) (d : DB M N) :
    recordingOracle M N W φ (r, d) =
      ∑ c, recordingCell N r.1.2 (d r.1.1) c * φ (r, Function.update d r.1.1 c) := by
  unfold recordingOracle
  rw [L36.mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Ne.symm hr']) (by simp)]
  simp only [if_true]
  have hs := L36.sum_agree d r.1.1
    (fun d' => recordingCell N r.1.2 (d r.1.1) (d' r.1.1) * φ (r, d'))
  simp only at hs
  rw [hs]
  simp only [Function.update_self]

lemma c417_split_sum (x : Fin M) (F : DB M N → ℝ) :
    ∑ d, F d = ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x = none),
      ∑ a, F (Function.update d0 x a) := by
  rw [← Finset.sum_product' (f := fun d0 a => F (Function.update d0 x a))]
  refine Finset.sum_nbij' (fun d => (Function.update d x none, d x))
    (fun q => Function.update q.1 x q.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    simp
  · intro q _; exact Finset.mem_univ _
  · intro d _
    simp
  · rintro ⟨d0, a⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    rw [← hq, Function.update_eq_self]
  · intro d _
    simp

lemma c417_swap_star : star (swapCell N) = swapCell N := by
  ext a b
  rw [Matrix.star_apply, L36.swap_symm N b a]
  rcases a with _ | y <;> rcases b with _ | y'
  · simp [L36.swap_none_none]
  · rw [L36.swap_none_some]
    simp [Complex.conj_ofReal]
  · rw [L36.swap_some_none]
    simp [Complex.conj_ofReal]
  · rw [L36.swap_some_some]
    split_ifs <;> simp

lemma c417_rec_unitary (p : ZMod N) : star (recordingCell N p) * recordingCell N p = 1 := by
  set S := swapCell N with hS
  set Dg : Matrix (Option (ZMod N)) (Option (ZMod N)) ℂ :=
    Matrix.diagonal (fun a : Option (ZMod N) => match a with | none => (1 : ℂ) | some y => phase p y)
    with hDg
  have hR : recordingCell N p = S * Dg * S := rfl
  have hω : omega N ≠ 0 := by
    intro h0
    have := L36.omega_norm N
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hD : star Dg * Dg = 1 := by
    rw [hDg, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    rcases a with _ | y
    · simp
    · simp only [Pi.star_apply]
      unfold phase
      rw [Complex.star_def, L36.conj_omega_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hω)
  rw [hR, star_mul, star_mul, c417_swap_star]
  calc S * (star Dg * S) * (S * Dg * S) = S * (star Dg * (S * S) * Dg) * S := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [L36.swap_sq, Matrix.mul_one, hD, Matrix.mul_one, L36.swap_sq]

lemma c417_recO_norm (y : H (Reg M N W × DB M N)) : ‖recordingOracle M N W y‖ = ‖y‖ := by
  have hs : ∀ g : Reg M N W × DB M N → ℝ, ∑ a, g a = ∑ r, ∑ d, g (r, d) :=
    fun g => Fintype.sum_prod_type g
  have h2 : ‖recordingOracle M N W y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hs, hs]
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [c417_recO_apply]
    rw [c417_split_sum r.1.1, c417_split_sum r.1.1]
    apply Finset.sum_congr rfl
    intro d0 _
    simp only [Function.update_self, Function.update_idem]
    exact L36.iso_sum (recordingCell N r.1.2) (c417_rec_unitary r.1.2)
      (fun c => y (r, Function.update d0 r.1.1 c))
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma c417_lift_apply (U : Matrix (Reg M N W) (Reg M N W) ℂ) (x : H (Reg M N W × DB M N))
    (r : Reg M N W) (d : DB M N) :
    liftAlgorithm M N W U x (r, d) =
      ∑ r', (star (fourierReg M N W) * U * fourierReg M N W) r r' * x (r', d) := by
  unfold liftAlgorithm
  rw [L36.mat_apply_fun, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single d]
  · apply Finset.sum_congr rfl
    intro r' _
    simp
  · intro d' _ hd'
    apply Finset.sum_eq_zero
    intro r' _
    simp [Ne.symm hd']
  · simp

lemma c417_compress_norm (J : H (Reg M N W × Input M N)) : ‖compress M N W J‖ = ‖J‖ := by
  have hs1 : ∀ g : Reg M N W × DB M N → ℝ, ∑ a, g a = ∑ r, ∑ d, g (r, d) :=
    fun g => Fintype.sum_prod_type g
  have hs2 : ∀ g : Reg M N W × Input M N → ℝ, ∑ a, g a = ∑ r, ∑ f, g (r, f) :=
    fun g => Fintype.sum_prod_type g
  have h2 : ‖compress M N W J‖ ^ 2 = ‖J‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hs1, hs2]
    apply Finset.sum_congr rfl
    intro r _
    have h := L36.cp_iso (fun f => J (r, f))
    simp only [L36.Cp] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro d _
    rw [c417_compress_apply]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma c417_compress_fix (J : H (Reg M N W × Input M N)) :
    compressedProjection M N W (compress M N W J) = compress M N W J := by
  unfold compressedProjection
  rw [ContinuousLinearMap.comp_apply]
  congr 1
  let Cm : Matrix (Reg M N W × DB M N) (Reg M N W × Input M N) ℂ :=
    fun a b => if a.1 = b.1 then ∏ x, compressCell N (a.2 x) (b.2 x) else 0
  have hC : compress M N W = mat Cm := rfl
  ext ⟨r, f⟩
  rw [hC, c417_adj, c417_mat_apply, ← hC]
  simp only [Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · have e : ∀ d : DB M N, star (Cm (r, d) (r, f)) * compress M N W J (r, d) =
        ∑ f', (L36.Cp f d * L36.Cp f' d) * J (r, f') := by
      intro d
      rw [c417_compress_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f' _
      have hs : star (Cm (r, d) (r, f)) = L36.Cp f d := by
        simp only [Cm, if_true]
        exact L36.cp_star f d
      rw [hs]
      simp only [L36.Cp]
      ring
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, L36.cp_orth]
    simp
  · intro r' _ hr'
    apply Finset.sum_eq_zero
    intro d _
    simp [Cm, hr']
  · simp

end Helpers417


section Main417

variable {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}

lemma c417_lift_coll (U : Matrix (Reg M N W) (Reg M N W) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg M N W) ℂ) (x : H (Reg M N W × DB M N)) :
    ‖collisionProjection M N W (liftAlgorithm M N W U x)‖ = ‖collisionProjection M N W x‖ := by
  set F := fourierReg M N W with hFdef
  have hF' := L36.fourierReg_unitary M N W
  have hF : F * star F = 1 := by
    ext a b
    have := congrFun (congrFun hF' a) b
    rw [Matrix.one_apply] at this ⊢
    exact this
  have hF2 : star F * F = 1 := mul_eq_one_comm.mp hF
  have hU' : star U * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    exact this
  have hV : star (star F * U * F) * (star F * U * F) = 1 := by
    rw [star_mul, star_mul, star_star]
    calc star F * (star U * F) * (star F * U * F) = star F * (star U * (F * star F) * U) * F := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF, Matrix.mul_one, hU', Matrix.mul_one, hF2]
  have h2 : ‖collisionProjection M N W (liftAlgorithm M N W U x)‖ ^ 2 =
      ‖collisionProjection M N W x‖ ^ 2 := by
    have hs : ∀ g : Reg M N W × DB M N → ℝ, ∑ a, g a = ∑ d, ∑ r, g (r, d) := by
      intro g
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold collisionProjection
    rw [L36.norm_sq_mask, L36.norm_sq_mask, hs, hs]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : HasCollision d
    · simp only [hd, if_true, c417_lift_apply]
      exact L36.iso_sum _ hV (fun r' => x (r', d))
    · simp [hd]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma c417_joint_uniform (A : Alg M N T W) (t : Fin (T+1)) :
    jointState A (PMF.uniformOfFintype (Input M N)) t = uniformJoint A t := by
  ext a
  simp only [jointState, uniformJoint, PiLp.toLp_apply, WithLp.ofLp_toLp,
    PMF.uniformOfFintype_apply]
  rw [mul_comm, div_eq_mul_inv]
  congr 1
  rw [← Complex.ofReal_inv, ← Real.sqrt_inv]
  congr 2
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [Input, ZMod.card]

lemma c417_orbitBound (hM : 0 < M) (A : Alg M N T W) (S : ℝ) (hspace : UsesSpace M N W S)
    (hsym : LabelSymmetric A) (t : Fin (T+1)) : OrbitBound S (recordingState A t) := by
  intro η
  rw [← lemma_3_2 hM A t]
  have h1 := c417_orbit_le (uniformJoint A t) η
  have hsym' : ∀ (t' : Fin (T+1)) (g : Equiv.Perm (ZMod N)),
      ((c417_pi g : Matrix.unitaryGroup (Input M N) ℂ) : Matrix (Input M N) (Input M N) ℂ) *
        reduced (jointState A (PMF.uniformOfFintype (Input M N)) t') *
        star ((c417_pi g : Matrix.unitaryGroup (Input M N) ℂ) :
          Matrix (Input M N) (Input M N) ℂ) =
      reduced (jointState A (PMF.uniformOfFintype (Input M N)) t') := by
    intro t' g
    rw [c417_joint_uniform]
    exact hsym t' g
  have hβ : WithLp.toLp 2 (fun f : Input M N => uniformJoint A t (η, f)) ∈
      (mat (reduced (jointState A (PMF.uniformOfFintype (Input M N)) t))).toLinearMap.range := by
    rw [c417_joint_uniform]
    exact c417_range _ η
  have h2 := lemma_4_3 hM A S hspace c417_pi (PMF.uniformOfFintype (Input M N)) hsym' t _ hβ
  exact le_trans (by exact_mod_cast h1) h2

lemma c417_state_norm (hM : 0 < M) (A : Alg M N T W) (t : Fin (T+1)) :
    ‖recordingState A t‖ = 1 := by
  rw [← lemma_3_2 hM A t, c417_compress_norm]
  have hfs : ∀ f : Input M N, ∑ r, ‖fourierState A f t r‖ ^ 2 = 1 := by
    intro f
    unfold fourierState
    simp only [L36.mat_apply']
    rw [L36.iso_sum (star (fourierReg M N W)) ?_ _]
    · exact L36.state_norm_sq A f t
    · rw [star_star]
      exact L36.fourierReg_unitary M N W
  have hNM : (0 : ℝ) < (N : ℝ) ^ M := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have h2 : ‖uniformJoint A t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hs : ∀ g : Reg M N W × Input M N → ℝ, ∑ a, g a = ∑ f, ∑ r, g (r, f) := by
      intro g
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hs]
    simp only [uniformJoint, PiLp.toLp_apply, WithLp.ofLp_toLp, norm_div, div_pow]
    have hsq : ‖((Real.sqrt ((N : ℝ) ^ M) : ℝ) : ℂ)‖ ^ 2 = (N : ℝ) ^ M := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hNM.le]
    simp only [hsq]
    simp_rw [← Finset.sum_div, hfs]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Input M N) : ℝ) = (N : ℝ) ^ M := by simp [Input, ZMod.card]
    rw [hc]
    field_simp
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at this

lemma c417_step (A : Alg M N T W) (i : Fin T) :
    recordingState A i.succ = liftAlgorithm M N W (A.U i.succ : Matrix _ _ ℂ)
      (recordingOracle M N W (recordingState A i.castSucc)) := by
  unfold recordingState
  rw [Fin.induction_succ]

lemma c417_progress_zero (A : Alg M N T W) : progress A 0 = 0 := by
  unfold progress
  rw [norm_eq_zero]
  ext a
  unfold collisionProjection
  rw [L36.mask_apply']
  unfold recordingState
  simp only [Fin.induction_zero]
  simp only [PiLp.toLp_apply, WithLp.ofLp_toLp, PiLp.zero_apply]
  by_cases h1 : HasCollision a.2
  · rw [if_pos h1]
    by_cases h2 : a.2 = fun _ => none
    · exfalso
      obtain ⟨x₁, x₂, y, -, hx, -⟩ := h1
      rw [h2] at hx
      simp at hx
    · rw [if_neg h2]
  · rw [if_neg h1]

lemma c417_mask_le {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) : ‖mask p v‖ ≤ ‖v‖ := by
  have h : ‖mask p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [L36.norm_sq_mask, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro a _
    split_ifs
    · exact le_refl _
    · positivity
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'

lemma c417_sector_sum (x : H (Reg M N W × DB M N)) :
    ∑ η : Reg M N W, ∑ I : Finset (Fin M), (I.card : ℝ) * ‖sectorProjection η I x‖ ^ 2 =
      ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖x a‖ ^ 2 := by
  have e : ∀ (η : Reg M N W) (I : Finset (Fin M)), (I.card : ℝ) * ‖sectorProjection η I x‖ ^ 2 =
      ∑ a : Reg M N W × DB M N, if a.1 = η ∧ occupied a.2 = I then (I.card : ℝ) * ‖x a‖ ^ 2
        else 0 := by
    intro η I
    unfold sectorProjection
    rw [L36.norm_sq_mask, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  simp_rw [e]
  rw [Finset.sum_congr rfl (fun η _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single (occupied a.2)]
    · simp
    · intro I _ hI
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hI h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro η _ hη
    apply Finset.sum_eq_zero
    intro I _
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hη h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma c417_occ_sum (φ : H (Reg M N W × DB M N)) (t : ℕ) (hsupp : SupportedAtMost t φ) :
    ∑ s ∈ Finset.range (t + 1), (s : ℝ) *
        ‖freeProjection M N W (occupancyProjection M N W s φ)‖ ^ 2 =
      ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖freeProjection M N W φ a‖ ^ 2 := by
  have e : ∀ s : ℕ, (s : ℝ) * ‖freeProjection M N W (occupancyProjection M N W s φ)‖ ^ 2 =
      ∑ a : Reg M N W × DB M N, if (occupied a.2).card = s then
        ((occupied a.2).card : ℝ) * ‖freeProjection M N W φ a‖ ^ 2 else 0 := by
    intro s
    unfold freeProjection occupancyProjection
    rw [L36.norm_sq_mask, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [L36.mask_apply', L36.mask_apply']
    by_cases h1 : ¬ HasCollision a.2 <;> by_cases h2 : (occupied a.2).card = s
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have hz : φ a = 0 := by
      by_contra hne
      exact h (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp a hne)))
    unfold freeProjection
    rw [L36.mask_apply', hz]
    simp

end Main417


end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Lemma 4.17, PDF 32 / printed 30. -/
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (S : ℝ) (hspace : UsesSpace M N W S)
    (hN : 9 ≤ N) (hS : logTwo N ≤ S) (hsym : LabelSymmetric A) :
    progress A (Fin.last T) ≤ 4*T/Real.sqrt N * Real.sqrt (min (T : ℝ) (2*S/logTwo N)) := by
  set B' := 2 * S / logTwo N with hB'
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hlog : 0 < logTwo N := by
    unfold logTwo
    apply div_pos
    · apply Real.log_pos
      linarith
    · exact Real.log_pos (by norm_num)
  have hB2 : 2 ≤ B' := by
    rw [hB', le_div_iff₀ hlog]
    linarith
  have hnorm := c417_state_norm hM A
  set c := 4 / Real.sqrt N * Real.sqrt (min (T : ℝ) B') with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hT : (T : ℝ) ≤ Real.sqrt N
  · have key : ∀ k : ℕ, ∀ hk : k ≤ T, progress A ⟨k, Nat.lt_succ_of_le hk⟩ ≤ k * c := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : progress A ⟨0, Nat.lt_succ_of_le hk⟩ = progress A 0 := rfl
        rw [h0, c417_progress_zero]
        simp
      | succ k ih =>
        intro hk
        have hk' : k < T := Nat.lt_of_succ_le hk
        have ihk := ih (Nat.le_of_lt hk')
        set i : Fin T := ⟨k, hk'⟩ with hi
        set φ := recordingState A i.castSucc with hφ
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T+1)) = i.succ := rfl
        have hprog_k : progress A ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩ =
            ‖collisionProjection M N W φ‖ := rfl
        have h1 : progress A ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
            ‖collisionProjection M N W (recordingOracle M N W φ)‖ := by
          unfold progress
          rw [hsucc, c417_step A i, c417_lift_coll _ (A.U i.succ).2]
        have hdec : φ = freeProjection M N W φ + collisionProjection M N W φ := by
          ext a
          unfold freeProjection collisionProjection
          simp only [PiLp.add_apply, L36.mask_apply']
          by_cases h : HasCollision a.2 <;> simp [h]
        have h2 : ‖collisionProjection M N W (recordingOracle M N W φ)‖ ≤
            ‖collisionProjection M N W (recordingOracle M N W (freeProjection M N W φ))‖ +
              ‖collisionProjection M N W φ‖ := by
          have e : collisionProjection M N W (recordingOracle M N W φ) =
              collisionProjection M N W (recordingOracle M N W (freeProjection M N W φ)) +
                collisionProjection M N W (recordingOracle M N W (collisionProjection M N W φ)) := by
            conv_lhs => rw [hdec]
            rw [map_add, map_add]
          rw [e]
          refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
          calc ‖collisionProjection M N W (recordingOracle M N W (collisionProjection M N W φ))‖
              ≤ ‖recordingOracle M N W (collisionProjection M N W φ)‖ := c417_mask_le _ _
            _ = ‖collisionProjection M N W φ‖ := c417_recO_norm _
        have hfree_idem : freeProjection M N W (freeProjection M N W φ) =
            freeProjection M N W φ := by
          ext a
          unfold freeProjection
          simp only [L36.mask_apply']
          split_ifs <;> simp
        have h35 := lemma_3_5 hM (freeProjection M N W φ) hfree_idem
        rw [c417_sector_sum] at h35
        have hsupp : SupportedAtMost k φ := lemma_3_4 hM A i.castSucc
        have hcomp : compressedProjection M N W φ = φ := by
          rw [hφ, ← lemma_3_2 hM A i.castSucc, c417_compress_fix]
        have horb : OrbitBound S φ := c417_orbitBound hM A S hspace hsym i.castSucc
        have hkN : ((k : ℕ) : ℝ) ≤ Real.sqrt N :=
          le_trans (by exact_mod_cast hk'.le) hT
        have h416 := corollary_4_16 hM S hN hS k hkN φ hcomp hsupp horb
        rw [c417_occ_sum φ k hsupp] at h416
        have hφ1 : ‖φ‖ = 1 := hnorm i.castSucc
        rw [hφ1, one_pow, mul_one] at h416
        have hmin : min (k : ℝ) B' ≤ min (T : ℝ) B' :=
          min_le_min_right _ (by exact_mod_cast hk'.le)
        have hfreebound : ‖collisionProjection M N W
            (recordingOracle M N W (freeProjection M N W φ))‖ ≤ c := by
          refine le_trans h35 ?_
          rw [hc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.sqrt_le_sqrt
          exact le_trans h416 hmin
        rw [h1]
        rw [hprog_k] at ihk
        push_cast
        have hring : ((k : ℝ) + 1) * c = k * c + c := by ring
        linarith
    have hfin := key T le_rfl
    have hlast : (⟨T, Nat.lt_succ_of_le le_rfl⟩ : Fin (T+1)) = Fin.last T := rfl
    rw [hlast] at hfin
    calc progress A (Fin.last T) ≤ T * c := hfin
      _ = 4 * T / Real.sqrt N * Real.sqrt (min (T : ℝ) B') := by
        rw [hc]
        ring
  · push_neg at hT
    have hp : progress A (Fin.last T) ≤ 1 := by
      unfold progress
      rw [← hnorm (Fin.last T)]
      exact c417_mask_le _ _
    have h3 : (3 : ℝ) ≤ Real.sqrt N := by
      have : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]
      exact Real.sqrt_le_sqrt hN9
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hminB : 1 ≤ min (T : ℝ) B' := le_min hT1 (by linarith)
    have hsq : 1 ≤ Real.sqrt (min (T : ℝ) B') := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hminB
    have hratio : 1 ≤ T / Real.sqrt N := by
      rw [le_div_iff₀ hsqrtN]
      linarith
    calc progress A (Fin.last T) ≤ 1 := hp
      _ ≤ 4 * (T / Real.sqrt N) * Real.sqrt (min (T : ℝ) B') := by nlinarith
      _ = 4 * T / Real.sqrt N * Real.sqrt (min (T : ℝ) B') := by ring
