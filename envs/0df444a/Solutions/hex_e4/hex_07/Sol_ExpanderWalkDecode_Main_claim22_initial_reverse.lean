-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim22_initial_reverse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:17:39.505861+00:00
-- url     : https://prove2.me/submissions/722a2c59-85ed-4f92-b9dd-f676311ff35e

import Mathlib
import Definitions.hex_56.hex_ce.Def_ExpanderWalkDecode_Main_WideWalk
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

end C22Lib

open ExpanderWalkDecode.Main C22Lib in
theorem solution {A : Type} [Fintype A] [Nonempty A] {m s q D : ℕ}
    (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s) (U : A → Matrix (Fin D) (Fin D) ℝ)
    (lam : ℝ) (t : ℕ) (hs : 0 < s) (hq : 0 < q) (hlam : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hinv : G.LocallyInvertible) (hA : G.IsExpander (lam ^ 2)) (hB : (cayley u).IsExpander lam)
    (hU : ∀ a, (U a)ᵀ = U a ∧ (U a)ᵀ * U a = 1) :
    ∀ ℓ : ℕ, ℓ ≤ t → Psi G u U lam 1 ℓ ≤ (1 + lam ^ 2) * muSq G u U ℓ := by
  classical
  intro ℓ _
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  set M : A → Matrix (Fin D) (Fin D) ℝ := Mka G u U ℓ with hM
  set W : A → Matrix (Fin D) (Fin D) ℝ := fun a => U a * M a with hW
  have hinj : ∀ i, Function.Injective fun v => G.nbr v i := by
    intro i v w h
    obtain ⟨i', hi'⟩ := hinv i
    have := congrArg (fun z => G.nbr z i') h
    simpa only [hi'] using this
  -- g(nbr a0 (hat b), b) = U a0 M a0
  have hg : ∀ a0 b, grk G u U 1 ℓ (G.nbr a0 (hat b)) b = W a0 := by
    intro a0 b
    unfold grk revCond favg
    have hset : ∀ l ∈ (Finset.univ.filter fun l : Latent A m s q 1 =>
        walk G u l (Fin.last 1) = G.nbr a0 (hat b) ∧ bseq u l.2.1 l.2.2 (1 - 1) = b),
        revProdU U (walk G u l) * Mka G u U ℓ (walk G u l 0) = W a0 := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨h1, h2⟩ := hl
      have hb : l.2.1 = b := h2
      have h1' : G.nbr l.1 (hat l.2.1) = G.nbr a0 (hat b) := h1
      rw [hb] at h1'
      have ha : l.1 = a0 := hinj _ h1'
      have hw0 : walk G u l 0 = a0 := ha
      simp [revProdU, hw0, hW, hM]
    have hne : (a0, b, fun _ => (⟨0, hq⟩ : Fin q)) ∈ (Finset.univ.filter fun l : Latent A m s q 1 =>
        walk G u l (Fin.last 1) = G.nbr a0 (hat b) ∧ bseq u l.2.1 l.2.2 (1 - 1) = b) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨rfl, rfl⟩
    rw [Finset.sum_congr rfl hset, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.2 ⟨_, hne⟩).ne'), one_smul]
  -- reindexing averages over (a, b)
  have hreidx : ∀ Φ : Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ,
      (avg fun ab : A × Inner m s => Φ (grk G u U 1 ℓ ab.1 ab.2)) = avg fun a => Φ (W a) := by
    intro Φ
    have hbij : Function.Bijective fun p : A × Inner m s => (G.nbr p.1 (hat p.2), p.2) := by
      rw [← Finite.injective_iff_bijective]
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj _ h1) rfl
    unfold avg
    rw [← Fintype.sum_bijective _ hbij (fun p => Φ (W p.1)) _ (fun p => by simp only [hg])]
    rw [Fintype.sum_prod_type, Fintype.card_prod]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have h1 : (0 : ℝ) < Fintype.card (Inner m s) := by exact_mod_cast Fintype.card_pos
    push_cast
    field_simp
  set S : Matrix (Fin D) (Fin D) ℝ := avg fun a => (M a)ᵀ * M a with hS
  set N := Nrk G u U 1 ℓ with hN
  have hNW : N = avg W := by
    rw [hN, Nrk]; exact hreidx id
  have hE : (avg fun ab : A × Inner m s => (grk G u U 1 ℓ ab.1 ab.2)ᵀ * grk G u U 1 ℓ ab.1 ab.2)
      = S := by
    rw [hreidx (fun X => Xᵀ * X), hS]
    congr 1; funext a
    simp only [hW, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U a)ᵀ, (hU a).2, Matrix.one_mul]
  set c : ℝ := (Fintype.card A : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  -- quadratic and bilinear forms
  have hSform : ∀ x y, x ⬝ᵥ (S *ᵥ y) = c * ∑ a, (M a *ᵥ x) ⬝ᵥ (M a *ᵥ y) := by
    intro x y
    rw [hS, avg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Matrix.mulVec_mulVec, dot_sym_mulVec]
  have hNx : ∀ x, N *ᵥ x = c • ∑ a, W a *ᵥ x := by
    intro x; rw [hNW, avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hWM : ∀ a x, (W a *ᵥ x) ⬝ᵥ (W a *ᵥ x) = (M a *ᵥ x) ⬝ᵥ (M a *ᵥ x) := by
    intro a x; rw [hW]; dsimp only
    rw [← Matrix.mulVec_mulVec, orth_dot _ (hU a).2]
  have hquad : ∀ x, (N *ᵥ x) ⬝ᵥ (N *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
    intro x
    rw [hNx, hSform]
    refine (jensen (fun a => W a *ᵥ x)).trans (le_of_eq ?_)
    simp only [hWM, hc]
  have hSpsd : ∀ x, 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    intro x; rw [hSform]
    exact mul_nonneg hc0 (Finset.sum_nonneg (fun a _ => dot_self_nonneg _))
  have hSle : ∀ x, x ⬝ᵥ (S *ᵥ x) ≤ ‖S‖ * (x ⬝ᵥ x) := fun x => quad_le S x (hSpsd x)
  -- ‖N‖² ≤ ‖S‖
  have hNnorm : ‖N‖ ^ 2 ≤ ‖S‖ := by
    have hb : ‖N‖ ≤ Real.sqrt ‖S‖ := by
      refine bridge2 N _ (Real.sqrt_nonneg _) (fun x => ?_)
      rw [Real.sq_sqrt (norm_nonneg _)]
      exact (hquad x).trans (hSle x)
    calc ‖N‖ ^ 2 ≤ (Real.sqrt ‖S‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = ‖S‖ := Real.sq_sqrt (norm_nonneg _)
  -- σ² ≤ ‖S‖
  have hV : ‖S - Nᵀ * N‖ ≤ ‖S‖ := by
    have hform : ∀ x y, x ⬝ᵥ ((S - Nᵀ * N) *ᵥ y)
        = c * ∑ a, (M a *ᵥ x) ⬝ᵥ (M a *ᵥ y) - (N *ᵥ x) ⬝ᵥ (N *ᵥ y) := by
      intro x y
      rw [Matrix.sub_mulVec, dotProduct_sub, hSform, ← Matrix.mulVec_mulVec, dot_sym_mulVec]
    refine norm_le_of_form _ _ (norm_nonneg _) (fun x y => ?_) (fun x => ?_) (fun x => ?_)
    · rw [hform, hform, dotProduct_comm (N *ᵥ x)]
      congr 2
      refine Finset.sum_congr rfl (fun a _ => dotProduct_comm _ _)
    · rw [hform, ← hSform]; linarith [hquad x]
    · rw [hform, ← hSform]; linarith [hSle x, dot_self_nonneg (N *ᵥ x)]
  unfold Psi sigmaSq muSq opNorm
  rw [hE]
  rw [← hN] at *
  have hl2 : 0 ≤ lam ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hV hl2]
