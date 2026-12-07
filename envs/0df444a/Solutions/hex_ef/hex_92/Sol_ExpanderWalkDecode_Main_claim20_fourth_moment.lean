-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim20_fourth_moment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:28:17.957156+00:00
-- url     : https://prove2.me/submissions/7070e38e-9fcc-4a44-a3c8-2f54181423ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_ce.Def_ExpanderWalkDecode_Main_WideWalk
import Theorems.hex_19.hex_a7.Thm_ExpanderWalkDecode_Main_claim18_split_walk
import Theorems.hex_6f.hex_8c.Thm_ExpanderWalkDecode_Main_claim19_reverse_outer_mixing
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix

namespace C22Lib
variable {D : ℕ}

lemma nsq (y : Fin D → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin D))‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma bridge1 (A : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h0 : 0 ≤ ‖(EuclideanSpace.equiv (Fin D) ℝ).symm (A *ᵥ (WithLp.toLp 2 x))‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h 2
  have e : ‖(EuclideanSpace.equiv (Fin D) ℝ).symm (A *ᵥ (WithLp.toLp 2 x))‖ ^ 2
      = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := nsq (A *ᵥ x)
  rw [mul_pow, nsq x, e] at h2
  exact h2

lemma bridge2 (A : Matrix (Fin D) (Fin D) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : Fin D → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  have e1 : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [← nsq]
  have e2 : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2
      = (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
    rw [← nsq]; rfl
  rw [← e1, ← e2, ← mul_pow] at hx
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num) |>.1 hx

open ExpanderWalkDecode.Main

lemma dot_sym_mulVec (A : Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma orth_dot (U : Matrix (Fin D) (Fin D) ℝ) (hU : Uᵀ * U = 1) (y : Fin D → ℝ) :
    (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
  rw [← dot_sym_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma cs_dot (x y : Fin D → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [dotProduct, sq] using this

lemma dot_self_nonneg (x : Fin D → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

/-- quadratic form bounded by the norm -/
lemma quad_le (S : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) (h0 : 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    x ⬝ᵥ (S *ᵥ x) ≤ ‖S‖ * (x ⬝ᵥ x) := by
  have h1 := cs_dot x (S *ᵥ x)
  have h2 := bridge1 S x
  have hx := dot_self_nonneg x
  have h3 : (x ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (‖S‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((S *ᵥ x) ⬝ᵥ (S *ᵥ x)) := h1
      _ ≤ (x ⬝ᵥ x) * (‖S‖ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 hx
      _ = (‖S‖ * (x ⬝ᵥ x)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ h0 (mul_nonneg (norm_nonneg _) hx) (by norm_num)).1 h3

/-- Jensen for the squared Euclidean norm of an average. -/
lemma jensen {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Fin D → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ • ∑ a, v a) ⬝ᵥ ((Fintype.card ι : ℝ)⁻¹ • ∑ a, v a)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ a, v a ⬝ᵥ v a := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have key : (∑ a, v a) ⬝ᵥ (∑ a, v a) ≤ (Fintype.card ι : ℝ) * ∑ a, v a ⬝ᵥ v a := by
    simp only [dotProduct, Finset.sum_apply]
    rw [Finset.sum_comm (f := fun a i => v a i * v a i), Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun a => v a i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    simpa [sq] using this
  have hinv : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.2 hc
  calc (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ((∑ a, v a) ⬝ᵥ (∑ a, v a)))
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
          ((Fintype.card ι : ℝ) * ∑ a, v a ⬝ᵥ v a)) := by gcongr
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ a, v a ⬝ᵥ v a := by field_simp

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
lemma psd_cs (V : Matrix (Fin D) (Fin D) ℝ)
    (hsym : ∀ x y, x ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ (V *ᵥ x)) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (V *ᵥ x))
    (x y : Fin D → ℝ) : (x ⬝ᵥ (V *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (V *ᵥ x)) * (y ⬝ᵥ (V *ᵥ y)) := by
  have h : ∀ t : ℝ, 0 ≤ (y ⬝ᵥ (V *ᵥ y)) * (t * t) + 2 * (x ⬝ᵥ (V *ᵥ y)) * t
      + x ⬝ᵥ (V *ᵥ x) := by
    intro t
    have := hpsd (x + t • y)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [hsym y x] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

lemma norm_le_of_form (V : Matrix (Fin D) (Fin D) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hsym : ∀ x y, x ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ (V *ᵥ x)) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (V *ᵥ x))
    (hle : ∀ x, x ⬝ᵥ (V *ᵥ x) ≤ c * (x ⬝ᵥ x)) : ‖V‖ ≤ c := by
  refine bridge2 V c hc (fun x => ?_)
  set y := V *ᵥ x
  have hcs := psd_cs V hsym hpsd x y
  have hxy : x ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by rw [hsym]
  rw [hxy] at hcs
  have hz := dot_self_nonneg y
  have h1 := hle x
  have h2 := hle y
  have hx0 := hpsd x
  have hy0 := hpsd y
  have hx := dot_self_nonneg x
  rcases hz.lt_or_eq with hzp | hz0
  · have : (y ⬝ᵥ y) ^ 2 ≤ (c * (x ⬝ᵥ x)) * (c * (y ⬝ᵥ y)) :=
      hcs.trans (mul_le_mul h1 h2 hy0 (by positivity))
    nlinarith
  · rw [← hz0]; positivity


section gen
variable {ι : Type} [Fintype ι]

lemma avg_mulVec (g : ι → Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    (avg g) *ᵥ x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, g i *ᵥ x := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec]

lemma TT_form (g : ι → Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    x ⬝ᵥ ((avg fun i => (g i)ᵀ * g i) *ᵥ y)
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ y) := by
  rw [avg_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Matrix.mulVec_mulVec, dot_sym_mulVec]

lemma var_form (g : ι → Matrix (Fin D) (Fin D) ℝ) (x y : Fin D → ℝ) :
    x ⬝ᵥ (((avg fun i => (g i)ᵀ * g i) - (avg g)ᵀ * avg g) *ᵥ y)
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ y)
        - ((avg g) *ᵥ x) ⬝ᵥ ((avg g) *ᵥ y) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, TT_form, ← Matrix.mulVec_mulVec, dot_sym_mulVec]

lemma var_psd [Nonempty ι] (g : ι → Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    ((avg g) *ᵥ x) ⬝ᵥ ((avg g) *ᵥ x) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ x) := by
  rw [avg_mulVec]; exact jensen _

lemma var_norm_le [Nonempty ι] (g : ι → Matrix (Fin D) (Fin D) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ x) ≤ C * (x ⬝ᵥ x)) :
    ‖(avg fun i => (g i)ᵀ * g i) - (avg g)ᵀ * avg g‖ ≤ C := by
  refine norm_le_of_form _ _ hC (fun x y => ?_) (fun x => ?_) (fun x => ?_)
  · rw [var_form, var_form, dotProduct_comm ((avg g) *ᵥ x)]
    congr 2
    exact Finset.sum_congr rfl (fun a _ => dotProduct_comm _ _)
  · rw [var_form]; linarith [var_psd g x]
  · rw [var_form]; linarith [h x, dot_self_nonneg ((avg g) *ᵥ x)]

lemma var_quad [Nonempty ι] (g : ι → Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ x) - ((avg g) *ᵥ x) ⬝ᵥ ((avg g) *ᵥ x)
      ≤ ‖(avg fun i => (g i)ᵀ * g i) - (avg g)ᵀ * avg g‖ * (x ⬝ᵥ x) := by
  have h0 : 0 ≤ x ⬝ᵥ (((avg fun i => (g i)ᵀ * g i) - (avg g)ᵀ * avg g) *ᵥ x) := by
    rw [var_form]; linarith [var_psd g x]
  have := quad_le _ x h0
  rwa [var_form] at this

lemma S_quad (g : ι → Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (g i *ᵥ x) ⬝ᵥ (g i *ᵥ x)
      ≤ ‖avg fun i => (g i)ᵀ * g i‖ * (x ⬝ᵥ x) := by
  have h0 : 0 ≤ x ⬝ᵥ ((avg fun i => (g i)ᵀ * g i) *ᵥ x) := by
    rw [TT_form]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => dot_self_nonneg _))
  have := quad_le _ x h0
  rwa [TT_form] at this

end gen

section expander
variable {m s q : ℕ}

lemma shift_bij : Function.Bijective (shift : Inner m s → Inner m s) := by
  refine Function.bijective_iff_has_inverse.2 ⟨shiftInv, fun b => ?_, fun b => ?_⟩
  · funext i; show b (finRotate s ((finRotate s).symm i)) = b i
    rw [Equiv.apply_symm_apply]
  · funext i; show b ((finRotate s).symm (finRotate s i)) = b i
    rw [Equiv.symm_apply_apply]

lemma step_bij (u : Fin q → Inner m s) (j : Fin q) :
    Function.Bijective fun b : Inner m s => shift (b + u j) :=
  shift_bij.comp (add_left_injective (u j)).bijective_of_finite

lemma sum_step {N : Type} [AddCommMonoid N] (u : Fin q → Inner m s) (j : Fin q)
    (φ : Inner m s → N) : ∑ b, φ (shift (b + u j)) = ∑ b, φ b :=
  Fintype.sum_bijective _ (step_bij u j) _ _ (fun _ => rfl)

lemma exp_scalar (u : Fin q → Inner m s) (hq : 0 < q) (lam : ℝ) (hlam : 0 ≤ lam)
    (hB : (cayley u).IsExpander lam) (g : Inner m s → ℝ) (hg : ∑ b, g b = 0) :
    ∑ b, ((q : ℝ)⁻¹ * ∑ j, g (shift (b + u j))) ^ 2 ≤ lam ^ 2 * ∑ b, g b ^ 2 := by
  set g' : Inner m s → ℝ := fun b => g (shift b) with hg'
  have hsum' : ∑ b, g' b = 0 := by
    rw [← hg]; exact Fintype.sum_bijective _ shift_bij _ _ (fun _ => rfl)
  have hsq' : ∑ b, g' b ^ 2 = ∑ b, g b ^ 2 :=
    Fintype.sum_bijective _ shift_bij _ _ (fun _ => rfl)
  have hadj : ∀ b, (cayley u).adj g' b = (q : ℝ)⁻¹ * ∑ j, g (shift (b + u j)) := by
    intro b; simp [RotGraph.adj, RotGraph.nbr, cayley, hg']
  have hadjsum : ∑ b, (cayley u).adj g' b = 0 := by
    simp only [hadj, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_step u _ (fun b => g b), hg, Finset.sum_const_zero, mul_zero]
  have h := hB ((cayley u).adj g') g' hadjsum hsum'
  simp only [hadj] at h
  rw [hsq'] at h
  set P := ∑ b, ((q : ℝ)⁻¹ * ∑ j, g (shift (b + u j))) ^ 2 with hP
  set Q := ∑ b, g b ^ 2 with hQ
  have hP' : ∑ b, ((q : ℝ)⁻¹ * ∑ j, g (shift (b + u j))) *
      ((q : ℝ)⁻¹ * ∑ j, g (shift (b + u j))) = P := by
    rw [hP]; simp [sq]
  rw [hP', abs_of_nonneg (by rw [hP]; positivity)] at h
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rcases hP0.lt_or_eq with hpos | hzero
  · have h2 : Real.sqrt P ≤ lam * Real.sqrt Q := by
      have hs := Real.sqrt_pos.2 hpos
      have : Real.sqrt P * Real.sqrt P ≤ lam * Real.sqrt Q * Real.sqrt P := by
        rw [Real.mul_self_sqrt hP0]; linarith
      exact le_of_mul_le_mul_right this hs
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hP0, mul_pow, Real.sq_sqrt hQ0] at h3
    exact h3
  · rw [← hzero]; positivity

lemma exp_vec {D : ℕ} (u : Fin q → Inner m s) (hq : 0 < q) (lam : ℝ) (hlam : 0 ≤ lam)
    (hB : (cayley u).IsExpander lam) (z : Inner m s → Fin D → ℝ) (hz : ∑ b, z b = 0) :
    ∑ b, ((q : ℝ)⁻¹ • ∑ j, z (shift (b + u j))) ⬝ᵥ ((q : ℝ)⁻¹ • ∑ j, z (shift (b + u j)))
      ≤ lam ^ 2 * ∑ b, z b ⬝ᵥ z b := by
  simp only [dotProduct]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b i => z b i * z b i), Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hzi : ∑ b, z b i = 0 := by
    have := congrFun hz i; simpa [Finset.sum_apply] using this
  have := exp_scalar u hq lam hlam hB (fun b => z b i) hzi
  simpa [sq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this

end expander


section core
variable {A : Type} [Fintype A] [Nonempty A] {m s q : ℕ}

lemma avg_prod {N : Type} [AddCommGroup N] [Module ℝ N] (F : A → Inner m s → N) :
    (avg fun ab : A × Inner m s => F ab.1 ab.2)
      = (Fintype.card A : ℝ)⁻¹ • ∑ a, (Fintype.card (Inner m s) : ℝ)⁻¹ • ∑ b, F a b := by
  rw [avg, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.smul_sum, smul_smul]
  congr 1; push_cast; rw [mul_inv]

lemma core (u : Fin q → Inner m s) (hq : 0 < q) (lam : ℝ) (hlam : 0 ≤ lam)
    (hB : (cayley u).IsExpander lam) (π : Inner m s → A → A)
    (hπ : ∀ b, Function.Bijective (π b)) (U : A → Matrix (Fin D) (Fin D) ℝ)
    (hU : ∀ a, (U a)ᵀ * U a = 1) (f : A → Inner m s → Matrix (Fin D) (Fin D) ℝ) :
    ‖(avg fun ab : A × Inner m s =>
        (U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j))))ᵀ *
          (U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j)))))
      - (avg fun ab : A × Inner m s => U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1)
          (shift (ab.2 + u j))))ᵀ *
        (avg fun ab : A × Inner m s => U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1)
          (shift (ab.2 + u j))))‖
    ≤ ‖avg fun a : A => (avg fun b : Inner m s => f a b)ᵀ * (avg fun b : Inner m s => f a b)‖
      + lam ^ 2 * ‖(avg fun ab : A × Inner m s => (f ab.1 ab.2)ᵀ * f ab.1 ab.2)
          - (avg fun ab : A × Inner m s => f ab.1 ab.2)ᵀ * (avg fun ab : A × Inner m s => f ab.1 ab.2)‖ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  set S0 := avg fun a : A => (avg fun b : Inner m s => f a b)ᵀ * (avg fun b : Inner m s => f a b)
  set V0 := (avg fun ab : A × Inner m s => (f ab.1 ab.2)ᵀ * f ab.1 ab.2)
          - (avg fun ab : A × Inner m s => f ab.1 ab.2)ᵀ * (avg fun ab : A × Inner m s => f ab.1 ab.2)
  refine var_norm_le (fun ab : A × Inner m s => U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1)
      (shift (ab.2 + u j)))) _ (by positivity) (fun x => ?_)
  set cA : ℝ := ((Fintype.card A : ℕ) : ℝ) with hcAdef
  set cB : ℝ := ((Fintype.card (Inner m s) : ℕ) : ℝ) with hcBdef
  have hcA : 0 < cA := by rw [hcAdef]; exact_mod_cast Fintype.card_pos
  have hcB : 0 < cB := by rw [hcBdef]; exact_mod_cast Fintype.card_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcq : (Fintype.card (Fin q) : ℝ) = q := by simp
  set y : A → Inner m s → Fin D → ℝ := fun a b => f a b *ᵥ x with hy
  set mv : A → Fin D → ℝ := fun a => cB⁻¹ • ∑ b, y a b with hmv
  have hm : ∀ a, (avg fun b : Inner m s => f a b) *ᵥ x = mv a := fun a => avg_mulVec _ x
  set z : A → Inner m s → Fin D → ℝ := fun a b => y a b - mv a with hz
  have hzsum : ∀ a, ∑ b, z a b = 0 := by
    intro a
    simp only [hz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hmv, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcB.ne', one_smul, sub_self]
  -- value of f' x
  have hF : ∀ a b, (U a * avg (fun j : Fin q => f (π b a) (shift (b + u j)))) *ᵥ x
      = U a *ᵥ (mv (π b a) + (q : ℝ)⁻¹ • ∑ j, z (π b a) (shift (b + u j))) := by
    intro a b
    rw [← Matrix.mulVec_mulVec, avg_mulVec, hcq]
    congr 1
    simp only [hz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hqR.ne', one_smul]
    abel
  set w : A → Inner m s → Fin D → ℝ := fun a b => (q : ℝ)⁻¹ • ∑ j, z a (shift (b + u j)) with hw
  have hwsum : ∀ a, ∑ b, w a b = 0 := by
    intro a
    simp only [hw, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [sum_step u _ (fun b => z a b), hzsum, Finset.sum_const_zero, smul_zero]
  have hwexp : ∀ a, ∑ b, w a b ⬝ᵥ w a b ≤ lam ^ 2 * ∑ b, z a b ⬝ᵥ z a b :=
    fun a => exp_vec u hq lam hlam hB (z a) (hzsum a)
  have hzvar : ∀ a, ∑ b, z a b ⬝ᵥ z a b = ∑ b, y a b ⬝ᵥ y a b - cB * (mv a ⬝ᵥ mv a) := by
    intro a
    have hys : ∑ b, y a b = cB • mv a := by
      simp only [hmv, smul_smul, mul_inv_cancel₀ hcB.ne', one_smul]
    have h1 : ∑ b, y a b ⬝ᵥ mv a = cB * (mv a ⬝ᵥ mv a) := by
      rw [← sum_dotProduct, hys, smul_dotProduct, smul_eq_mul]
    have h2 : ∑ b, mv a ⬝ᵥ y a b = cB * (mv a ⬝ᵥ mv a) := by
      rw [← dotProduct_sum, hys, dotProduct_smul, smul_eq_mul]
    have h3 : ∑ _b : Inner m s, mv a ⬝ᵥ mv a = cB * (mv a ⬝ᵥ mv a) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [hz, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib]
    rw [h1, h2, h3]
    ring
  -- the main sum
  have hmain : ∑ ab : A × Inner m s,
      ((U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j)))) *ᵥ x) ⬝ᵥ
      ((U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j)))) *ᵥ x)
      ≤ ∑ a, (cB * (mv a ⬝ᵥ mv a) + lam ^ 2 * (∑ b, y a b ⬝ᵥ y a b - cB * (mv a ⬝ᵥ mv a))) := by
    simp only [hF, orth_dot _ (hU _)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hre : ∀ b : Inner m s, ∑ a, (mv (π b a) + w (π b a) b) ⬝ᵥ (mv (π b a) + w (π b a) b)
        = ∑ a, (mv a + w a b) ⬝ᵥ (mv a + w a b) :=
      fun b => Fintype.sum_bijective _ (hπ b) _ _ (fun _ => rfl)
    simp only [hw] at hre
    rw [Finset.sum_congr rfl (fun b _ => hre b), Finset.sum_comm]
    refine Finset.sum_le_sum (fun a _ => ?_)
    have hexp : ∀ b, (mv a + w a b) ⬝ᵥ (mv a + w a b)
        = mv a ⬝ᵥ mv a + 2 * (mv a ⬝ᵥ w a b) + w a b ⬝ᵥ w a b := by
      intro b
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm (w a b) (mv a)]; ring
    have hcross : ∑ b, mv a ⬝ᵥ w a b = 0 := by
      rw [← dotProduct_sum, hwsum, dotProduct_zero]
    have := hwexp a
    simp only [hw] at hexp hcross this
    rw [Finset.sum_congr rfl (fun b _ => hexp b), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hzvar a]
    linarith
  -- convert to averages
  have hS0 := S_quad (fun a : A => avg fun b : Inner m s => f a b) x
  simp only [hm] at hS0
  have hV0 := var_quad (fun ab : A × Inner m s => f ab.1 ab.2) x
  have hjen : ((avg fun ab : A × Inner m s => f ab.1 ab.2) *ᵥ x) ⬝ᵥ
      ((avg fun ab : A × Inner m s => f ab.1 ab.2) *ᵥ x) ≤ cA⁻¹ * ∑ a, mv a ⬝ᵥ mv a := by
    have e : (avg fun ab : A × Inner m s => f ab.1 ab.2) *ᵥ x = cA⁻¹ • ∑ a, mv a := by
      rw [avg_prod, Matrix.smul_mulVec, Matrix.sum_mulVec]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    rw [e]; exact jensen mv
  have hcard : (Fintype.card (A × Inner m s) : ℝ)⁻¹ = cA⁻¹ * cB⁻¹ := by
    rw [Fintype.card_prod]; push_cast; rw [mul_inv]
  rw [hcard] at hV0 ⊢
  rw [Fintype.sum_prod_type] at hV0
  have hx0 := dot_self_nonneg x
  have hl2 : 0 ≤ lam ^ 2 := by positivity
  have hY : ∑ a, ∑ b, y a b ⬝ᵥ y a b = ∑ a, ∑ b, (f a b *ᵥ x) ⬝ᵥ (f a b *ᵥ x) := rfl
  have hmain' : cA⁻¹ * cB⁻¹ * (∑ a, ∑ b, (f a b *ᵥ x) ⬝ᵥ (f a b *ᵥ x))
      - cA⁻¹ * ∑ a, mv a ⬝ᵥ mv a ≤ ‖V0‖ * (x ⬝ᵥ x) := by linarith
  have hsumsplit : ∑ a, (cB * (mv a ⬝ᵥ mv a) + lam ^ 2 * (∑ b, y a b ⬝ᵥ y a b - cB * (mv a ⬝ᵥ mv a)))
      = cB * ∑ a, mv a ⬝ᵥ mv a + lam ^ 2 * (∑ a, ∑ b, y a b ⬝ᵥ y a b - cB * ∑ a, mv a ⬝ᵥ mv a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hsumsplit] at hmain
  calc cA⁻¹ * cB⁻¹ * ∑ ab : A × Inner m s,
      ((U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j)))) *ᵥ x) ⬝ᵥ
      ((U ab.1 * avg (fun j : Fin q => f (π ab.2 ab.1) (shift (ab.2 + u j)))) *ᵥ x)
      ≤ cA⁻¹ * cB⁻¹ * (cB * ∑ a, mv a ⬝ᵥ mv a + lam ^ 2 * (∑ a, ∑ b, y a b ⬝ᵥ y a b
          - cB * ∑ a, mv a ⬝ᵥ mv a)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = cA⁻¹ * ∑ a, mv a ⬝ᵥ mv a + lam ^ 2 * (cA⁻¹ * cB⁻¹ * (∑ a, ∑ b, y a b ⬝ᵥ y a b)
          - cA⁻¹ * ∑ a, mv a ⬝ᵥ mv a) := by field_simp
    _ ≤ ‖S0‖ * (x ⬝ᵥ x) + lam ^ 2 * (‖V0‖ * (x ⬝ᵥ x)) := by
        exact add_le_add hS0 (mul_le_mul_of_nonneg_left (by rw [hY]; exact hmain') hl2)
    _ = (‖S0‖ + lam ^ 2 * ‖V0‖) * (x ⬝ᵥ x) := by ring

end core
end C22Lib

namespace C16Walk
open ExpanderWalkDecode.Main

variable {A : Type} {m s q k : ℕ}

lemma genAt_tail (u : Fin q → Inner m s) (js : Fin (k + 1) → Fin q) (i : ℕ) :
    genAt u js (i + 1) = genAt u (Fin.tail js) i := by
  unfold genAt
  by_cases h : i < k
  · rw [dif_pos (by omega), dif_pos h]; rfl
  · rw [dif_neg (by omega), dif_neg h]

lemma bseq_succ (u : Fin q → Inner m s) (b : Inner m s) (js : Fin (k + 1) → Fin q) (i : ℕ) :
    bseq u b js (i + 1) = bseq u (shift (b + u (js 0))) (Fin.tail js) i := by
  induction i with
  | zero => show shift (b + genAt u js 0) = _; unfold genAt; rw [dif_pos (by omega)]; rfl
  | succ i ih =>
    show shift (bseq u b js (i + 1) + genAt u js (i + 1)) = shift (bseq u _ _ i + genAt u _ i)
    rw [ih, genAt_tail]

lemma aseq_succ (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s) (a : A)
    (b : Inner m s) (js : Fin (k + 1) → Fin q) (i : ℕ) :
    aseq G u a b js (i + 1) = aseq G u (G.nbr a (hat b)) (shift (b + u (js 0))) (Fin.tail js) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show G.nbr (aseq G u a b js (i + 1)) (hat (bseq u b js (i + 1))) = G.nbr (aseq G u _ _ _ i) _
    rw [ih, bseq_succ]

lemma prodU_succ {D : ℕ} (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s)
    (U : A → Matrix (Fin D) (Fin D) ℝ) (a : A) (b : Inner m s) (js : Fin (k + 1) → Fin q) :
    prodU U (walk G u ((a, b, js) : Latent A m s q (k + 1)))
      = U a * prodU U (walk G u ((G.nbr a (hat b), shift (b + u (js 0)), Fin.tail js) :
          Latent A m s q k)) := by
  unfold prodU
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  congr 1
  funext i
  show U (aseq G u a b js ((Fin.succ i : Fin (k + 2)) : ℕ)) = U (aseq G u _ _ _ i)
  rw [Fin.val_succ, aseq_succ]

lemma avg_equiv {X Y N : Type} [Fintype X] [Fintype Y] [AddCommGroup N] [Module ℝ N]
    (e : X ≃ Y) (F : Y → N) : avg (fun x => F (e x)) = avg F := by
  unfold avg; rw [Fintype.card_congr e, Equiv.sum_comp e F]

lemma avg_prod' {X Y N : Type} [Fintype X] [Fintype Y] [AddCommGroup N] [Module ℝ N]
    (F : X → Y → N) : avg (fun p : X × Y => F p.1 p.2) = avg fun x => avg fun y => F x y := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.smul_sum, smul_smul]
  congr 1; push_cast; rw [mul_inv]

lemma mul_avg {X : Type} [Fintype X] {D : ℕ} (Mx : Matrix (Fin D) (Fin D) ℝ)
    (F : X → Matrix (Fin D) (Fin D) ℝ) : Mx * avg F = avg (fun x => Mx * F x) := by
  unfold avg; rw [Matrix.mul_smul, Matrix.mul_sum]

lemma fk_succ [Fintype A] {D : ℕ} (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s)
    (U : A → Matrix (Fin D) (Fin D) ℝ) (a : A) (b : Inner m s) :
    fk G u U (k + 1) a b
      = U a * avg (fun j : Fin q => fk G u U k (G.nbr a (hat b)) (shift (b + u j))) := by
  unfold fk fwdCond
  simp only [prodU_succ]
  rw [← avg_equiv (Fin.consEquiv fun _ => Fin q), mul_avg]
  simp only [mul_avg]
  rw [← avg_prod']
  rfl

end C16Walk

lemma Mk_sq_le {A : Type} [Fintype A] [Nonempty A] {m s q D : ℕ}
    (G : ExpanderWalkDecode.Main.RotGraph A (Fin m → ZMod 2))
    (u : Fin q → ExpanderWalkDecode.Main.Inner m s) (U : A → Matrix (Fin D) (Fin D) ℝ) (k : ℕ) :
    ‖ExpanderWalkDecode.Main.Mk G u U k‖ ^ 2 ≤ ExpanderWalkDecode.Main.muSq G u U k := by
  open ExpanderWalkDecode.Main C22Lib C16Walk in
  have e : Mk G u U k = avg fun a => Mka G u U k a := by
    unfold Mk Mka; exact avg_prod' (fun a b => fk G u U k a b)
  have hS0 : 0 ≤ muSq G u U k := norm_nonneg _
  have hb : ‖Mk G u U k‖ ≤ Real.sqrt (muSq G u U k) := by
    refine bridge2 _ _ (Real.sqrt_nonneg _) (fun x => ?_)
    rw [Real.sq_sqrt hS0, e]
    exact (var_psd (fun a => Mka G u U k a) x).trans (S_quad (fun a => Mka G u U k a) x)
  calc ‖Mk G u U k‖ ^ 2 ≤ (Real.sqrt (muSq G u U k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = muSq G u U k := Real.sq_sqrt hS0

lemma alg20 (lam μ a b τ σ μk X : ℝ) (hlam : 0 < lam) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hτ0 : 0 ≤ τ) (hσ0 : 0 ≤ σ) (hμ0 : 0 ≤ μ) (hmuk : a ^ 2 ≤ μk)
    (h18 : μ ≤ X + lam * τ * σ) (h19 : X ≤ a * b + lam ^ 2 * τ * σ) :
    μ ^ 2 ≤ (1 + lam) ^ 2 / lam ^ 2 * (μk + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2) := by
  have hμ : μ ≤ a * b + (lam + lam ^ 2) * (τ * σ) := by nlinarith
  have hcs : (a * b + (lam * τ) * (lam * σ)) ^ 2
      ≤ (μk + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2) := by
    have h1 : (a * b + (lam * τ) * (lam * σ)) ^ 2
        ≤ (a ^ 2 + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2) := by
      nlinarith [sq_nonneg (a * (lam * σ) - (lam * τ) * b)]
    have h2 : (a ^ 2 + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2)
        ≤ (μk + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hcd : 0 ≤ (lam * τ) * (lam * σ) := by positivity
  have hL1 : 1 ≤ (1 + lam) / lam := by rw [le_div_iff₀ hlam]; linarith
  have hL : a * b + (lam + lam ^ 2) * (τ * σ)
      ≤ (1 + lam) / lam * (a * b + (lam * τ) * (lam * σ)) := by
    have e : (lam + lam ^ 2) * (τ * σ) = (1 + lam) / lam * ((lam * τ) * (lam * σ)) := by
      field_simp
    rw [e, mul_add]
    nlinarith
  have hfin : μ ≤ (1 + lam) / lam * (a * b + (lam * τ) * (lam * σ)) := hμ.trans hL
  calc μ ^ 2 ≤ ((1 + lam) / lam * (a * b + (lam * τ) * (lam * σ))) ^ 2 :=
        pow_le_pow_left₀ hμ0 hfin 2
    _ = (1 + lam) ^ 2 / lam ^ 2 * (a * b + (lam * τ) * (lam * σ)) ^ 2 := by
        rw [mul_pow, div_pow]
    _ ≤ (1 + lam) ^ 2 / lam ^ 2 * ((μk + lam ^ 2 * τ ^ 2) * (b ^ 2 + lam ^ 2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

open ExpanderWalkDecode.Main in
open scoped Matrix Matrix.Norms.L2Operator in
theorem solution {A : Type} [Fintype A] [Nonempty A] {m s q D : ℕ}
    (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s) (U : A → Matrix (Fin D) (Fin D) ℝ)
    (lam : ℝ) (t : ℕ) (hs : 0 < s) (hq : 0 < q) (hlam : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hinv : G.LocallyInvertible) (hA : G.IsExpander (lam ^ 2)) (hB : (cayley u).IsExpander lam)
    (hU : ∀ a, (U a)ᵀ = U a ∧ (U a)ᵀ * U a = 1) :
    ∀ r k : ℕ, 1 ≤ r → r ≤ s → k + r ≤ t →
      muSq G u U (k + r) ^ 2 ≤
        (1 + lam) ^ 2 / lam ^ 2 * Phi G u U lam k * Psi G u U lam r (k + r) := by
  intro r k hr hrs hkr
  have h18 := claim18_split_walk G u U lam t hs hq hlam hlam4 hinv hA hB hU r k hr hrs hkr
  have h19 := claim19_reverse_outer_mixing G u U lam t hs hq hlam hlam4 hinv hA hB hU r k (k + r)
    hr hrs (by omega) hkr
  have hT : opNorm ((Mk G u U k)ᵀ * Nrk G u U r (k + r))
      ≤ ‖Mk G u U k‖ * ‖Nrk G u U r (k + r)‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans (le_of_eq ?_)
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have h19' := h19.trans (add_le_add_left hT _)
  have key := alg20 lam (muSq G u U (k + r)) ‖Mk G u U k‖ ‖Nrk G u U r (k + r)‖
    (Real.sqrt (tauSq G u U k)) (Real.sqrt (sigmaSq G u U r (k + r))) (muSq G u U k) _ hlam
    (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _)
    (Mk_sq_le G u U k) h18 h19'
  have e1 : Real.sqrt (tauSq G u U k) ^ 2 = tauSq G u U k := Real.sq_sqrt (norm_nonneg _)
  have e2 : Real.sqrt (sigmaSq G u U r (k + r)) ^ 2 = sigmaSq G u U r (k + r) :=
    Real.sq_sqrt (norm_nonneg _)
  rw [e1, e2] at key
  exact key
