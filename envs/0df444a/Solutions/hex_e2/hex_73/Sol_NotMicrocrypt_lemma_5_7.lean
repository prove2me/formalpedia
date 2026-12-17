-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:10:54.090043+00:00
-- url     : https://prove2.me/submissions/4ae4f257-1455-42f6-ac97-de69389d43d2

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private lemma re_star_mul_le (z w : ℂ) : (star z * w).re ≤ ‖z‖ * ‖w‖ := by
  calc (star z * w).re ≤ ‖star z * w‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_star]

private lemma norm_sub_sq' (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star z * w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring

private lemma sq_norm_eq_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re] <;> ring

private lemma cs' {V : Type} [Fintype V] (a b : V → ℂ) :
    (∑ v, star (a v) * b v).re ≤ norm2 a * norm2 b := by
  unfold norm2
  calc (∑ v, star (a v) * b v).re = ∑ v, (star (a v) * b v).re := Complex.re_sum _ _
    _ ≤ ∑ v, ‖a v‖ * ‖b v‖ := Finset.sum_le_sum fun v _ => re_star_mul_le _ _
    _ ≤ Real.sqrt (∑ v, ‖a v‖ ^ 2) * Real.sqrt (∑ v, ‖b v‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private lemma norm2_sq {V : Type} [Fintype V] (a : V → ℂ) : norm2 a ^ 2 = ∑ v, ‖a v‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun v _ => sq_nonneg _)

private lemma key {O V ι : Type} [Fintype O] [Fintype V] [Fintype ι] (A B : O → V → ℂ)
    (ψ φ : ι → ℂ)
    (hA : ∑ o, ∑ v, ‖A o v‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2) (hB : ∑ o, ∑ v, ‖B o v‖ ^ 2 = ∑ i, ‖φ i‖ ^ 2)
    (hAB : (∑ o, ∑ v, star (A o v) * B o v).re = (∑ i, star (ψ i) * φ i).re) :
    hell (fun o => norm2 (A o) ^ 2) (fun o => norm2 (B o) ^ 2) ≤ norm2 (ψ - φ) := by
  unfold hell
  have hnA : ∀ o, Real.sqrt (norm2 (A o) ^ 2) = norm2 (A o) := fun o =>
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have hnB : ∀ o, Real.sqrt (norm2 (B o) ^ 2) = norm2 (B o) := fun o =>
    Real.sqrt_sq (Real.sqrt_nonneg _)
  simp only [hnA, hnB]
  change Real.sqrt _ ≤ Real.sqrt (∑ i, ‖(ψ - φ) i‖ ^ 2)
  apply Real.sqrt_le_sqrt
  have e1 : ∑ o, (norm2 (A o) - norm2 (B o)) ^ 2 =
      ∑ o, norm2 (A o) ^ 2 + ∑ o, norm2 (B o) ^ 2 - 2 * ∑ o, norm2 (A o) * norm2 (B o) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  have e2 : ∑ i, ‖(ψ - φ) i‖ ^ 2 =
      ∑ i, ‖ψ i‖ ^ 2 + ∑ i, ‖φ i‖ ^ 2 - 2 * (∑ i, star (ψ i) * φ i).re := by
    simp only [Pi.sub_apply, norm_sub_sq']
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [e1, e2]
  simp only [norm2_sq]
  rw [hA, hB, ← hAB]
  have : (∑ o, ∑ v, star (A o v) * B o v).re ≤ ∑ o, norm2 (A o) * norm2 (B o) := by
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun o _ => cs' (A o) (B o)
  linarith

private lemma sq_norm_eq_re' (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := sq_norm_eq_re z

private lemma tens_inner {T Rf : Type} [Fintype T] [Fintype Rf] (χ : T → ℂ) (hχ : IsUnitVec χ)
    (u w : Rf → ℂ) :
    ∑ v : T × Rf, star (χ v.1 * u v.2) * (χ v.1 * w v.2) = ∑ r, star (u r) * w r := by
  rw [Fintype.sum_prod_type]
  have hχ' : ∑ t, star (χ t) * χ t = 1 := by
    have : ((∑ t, ‖χ t‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hχ]; simp
    rw [← this]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  calc ∑ t, ∑ r, star (χ t * u r) * (χ t * w r)
      = ∑ t, star (χ t) * χ t * ∑ r, star (u r) * w r := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [star_mul']
        ring
    _ = ∑ r, star (u r) * w r := by rw [← Finset.sum_mul, hχ', one_mul]

/-- Part (28): measurement operators with `Σ M_z† M_z = 1`. -/
private lemma part1 {T Rf Zo : Type} [Fintype T] [DecidableEq T] [Fintype Rf] [DecidableEq Rf]
    [Fintype Zo] (Mz : Zo → Matrix (T × Rf) (T × Rf) ℂ) (hM : ∑ z, (Mz z)ᴴ * Mz z = 1)
    (χ : T → ℂ) (b c : Rf → ℂ) (hχ : IsUnitVec χ) (hb : IsUnitVec b) (hc : IsUnitVec c) :
    hell (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * b p.2) ^ 2)
      (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * c p.2) ^ 2) ≤ norm2 (b - c) := by
  -- the general identity Σ_z ⟨M_z u, M_z w⟩ = ⟨u, w⟩
  have hsum : ∀ u w : T × Rf → ℂ,
      ∑ z, ∑ v, star ((Mz z *ᵥ u) v) * (Mz z *ᵥ w) v = ∑ v, star (u v) * w v := by
    intro u w
    have h1 : ∀ z, ∑ v, star ((Mz z *ᵥ u) v) * (Mz z *ᵥ w) v =
        star u ⬝ᵥ (((Mz z)ᴴ * Mz z) *ᵥ w) := by
      intro z
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rfl
    simp_rw [h1]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hM, Matrix.one_mulVec]
    rfl
  -- tensor products
  have htens : ∀ u w : Rf → ℂ,
      ∑ v : T × Rf, star (χ v.1 * u v.2) * (χ v.1 * w v.2) = ∑ r, star (u r) * w r := by
    intro u w
    rw [Fintype.sum_prod_type]
    have hχ' : ∑ t, star (χ t) * χ t = 1 := by
      have : ((∑ t, ‖χ t‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hχ]; simp
      rw [← this]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      rfl
    calc ∑ t, ∑ r, star (χ t * u r) * (χ t * w r)
        = ∑ t, star (χ t) * χ t * ∑ r, star (u r) * w r := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [star_mul']
          ring
      _ = ∑ r, star (u r) * w r := by rw [← Finset.sum_mul, hχ', one_mul]
  have hnorm : ∀ (u : T × Rf → ℂ), ∑ z, ∑ v, ‖(Mz z *ᵥ u) v‖ ^ 2 = (∑ v, star (u v) * u v).re := by
    intro u
    simp_rw [sq_norm_eq_re]
    rw [← hsum u u]
    simp_rw [Complex.re_sum]
  apply key (fun z => Mz z *ᵥ fun p => χ p.1 * b p.2) (fun z => Mz z *ᵥ fun p => χ p.1 * c p.2) b c
  · rw [hnorm, htens]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq_norm_eq_re]
  · rw [hnorm, htens]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq_norm_eq_re]
  · rw [hsum, htens]

section swap2

variable {X : Type} [Fintype X] [DecidableEq X]


private lemma cswap_mulVec (v : Bool × X × X → ℂ) (c : Bool) (x y : X) :
    ((cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ) *ᵥ v) (c, x, y) =
      if c then v (true, y, x) else v (false, x, y) := by
  cases c <;>
  simp [cswap, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma w_dot (a s : Bool) (x y : X) (u : Bool × X × X → ℂ) :
    star (swapMeasVec a s x y) ⬝ᵥ u =
      star (1 / (Real.sqrt 2 : ℂ)) * u (false, x, y) +
        star ((sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) *
          u (true, x, y) := by
  have hst : (star (swapMeasVec a s x y) : Bool × X × X → ℂ) =
      Pi.single (false, x, y) (star (1 / (Real.sqrt 2 : ℂ))) +
        Pi.single (true, x, y) (star ((sigmaOf s : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I) /
          (Real.sqrt 2 : ℂ))) := by
    funext i
    rcases i with ⟨c, x', y'⟩
    simp only [Pi.star_apply, swapMeasVec, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases h : x' = x ∧ y' = y
    · obtain ⟨rfl, rfl⟩ := h
      cases c <;> simp
    · have h' : ¬ (x' = x ∧ y' = y) := h
      cases c <;> simp [h']
      all_goals (intro hx; exact absurd ⟨hx, ‹_›⟩ h' )
  rw [hst, add_dotProduct, single_dotProduct, single_dotProduct]


/-- `|+⟩ ⊗ Ψ` written on `(C, A, B)`. -/
private noncomputable def Phv (Ψ : X × X → ℂ) : Bool × X × X → ℂ :=
  fun i => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Ψ (i.2.1, i.2.2)

private lemma r_mul_r : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma r_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  exact_mod_cast this.ne'

private lemma swapInput_proj (Ψ : X × X → ℂ) :
    swapInput (proj Ψ) = Matrix.vecMulVec (Phv Ψ) (star (Phv Ψ)) := by
  ext i j
  simp only [swapInput, proj, Phv, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, map_inv₀]
  have h := r_mul_r
  have hr := r_ne
  field_simp
  linear_combination (Ψ (i.2.1, i.2.2) * (starRingEnd ℂ) (Ψ (j.2.1, j.2.2))) * h

private lemma conj_vecMulVec {n : Type} [Fintype n] (A : Matrix n n ℂ) (u : n → ℂ) :
    A * Matrix.vecMulVec u (star u) * Aᴴ = Matrix.vecMulVec (A *ᵥ u) (star (A *ᵥ u)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private lemma quad {n : Type} [Fintype n] (w v : n → ℂ) :
    star w ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w) = (star w ⬝ᵥ v) * star (star w ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    star_star]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The closed-form amplitude of outcome `(α, σ, x, y)` of `M` on `Ψ`. -/
private noncomputable def camp (Ψ : X × X → ℂ) (o : Bool × Bool × X × X) : ℂ :=
  (1 / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) * (Ψ (o.2.2.1, o.2.2.2) +
    (sigmaOf o.2.1 : ℂ) * star (Complex.exp ((alphaOf o.1 : ℂ) * Complex.I)) * Ψ (o.2.2.2, o.2.2.1))

private lemma dot_closed (Ψ : X × X → ℂ) (o : Bool × Bool × X × X) :
    star (swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2) ⬝ᵥ
      ((cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ) *ᵥ Phv Ψ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * camp Ψ o := by
  rw [w_dot, cswap_mulVec, cswap_mulVec]
  simp only [if_true, if_false, Bool.false_eq_true, Phv, camp]
  have h := r_mul_r
  have hr := r_ne
  simp only [star_div₀, star_mul', star_one, Complex.star_def, Complex.conj_ofReal]
  field_simp
  linear_combination (-1) * (Ψ (o.2.2.1, o.2.2.2) + ↑(sigmaOf o.2.1) *
    (starRingEnd ℂ) (Complex.exp (↑(alphaOf o.1) * Complex.I)) * Ψ (o.2.2.2, o.2.2.1)) * h

private lemma swapLaw_proj (Ψ : X × X → ℂ) (o : Bool × Bool × X × X) :
    swapLaw (proj Ψ) o = ‖camp Ψ o‖ ^ 2 := by
  unfold swapLaw
  rw [swapInput_proj, conj_vecMulVec, quad, dot_closed]
  have hstr : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have e : ((Real.sqrt 2 : ℝ) : ℂ) * camp Ψ o * star (((Real.sqrt 2 : ℝ) : ℂ) * camp Ψ o) =
      (2 : ℂ) * (star (camp Ψ o) * camp Ψ o) := by
    rw [star_mul', hstr]
    linear_combination (camp Ψ o * star (camp Ψ o)) * r_mul_r
  rw [e, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, sq_norm_eq_re']
  ring


private lemma camp_pair (Ψ Ψ' : X × X → ℂ) (a : Bool) (x y : X) :
    ∑ s : Bool, star (camp Ψ (a, s, x, y)) * camp Ψ' (a, s, x, y) =
      (1 / 4) * (star (Ψ (x, y)) * Ψ' (x, y) + star (Ψ (y, x)) * Ψ' (y, x)) := by
  rw [Fintype.sum_bool]
  simp only [camp, sigmaOf, if_true, if_false, Bool.false_eq_true]
  set e := Complex.exp ((alphaOf a : ℂ) * Complex.I) with he_def
  set c : ℂ := 1 / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) with hc_def
  have he : e * star e = 1 := by
    have h1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I (alphaOf a)
    have h2 : e * star e = ((Complex.normSq e : ℝ) : ℂ) := Complex.mul_conj e
    rw [h2, Complex.normSq_eq_norm_sq, h1]
    norm_num
  have hc : star c * c = 1 / 8 := by
    have hstr : star c = c := by
      rw [hc_def, star_div₀, star_one, star_mul', Complex.star_def, Complex.conj_ofReal]
      simp [map_ofNat]
    rw [hstr, hc_def]
    have h := r_mul_r
    have hr := r_ne
    field_simp
    linear_combination (-4) * h
  simp only [star_mul', star_add, star_star, Complex.ofReal_one, Complex.ofReal_neg, star_one,
    star_neg, one_mul, neg_mul]
  linear_combination (2 * star (Ψ (x, y)) * Ψ' (x, y) + 2 * e * star e * star (Ψ (y, x)) *
    Ψ' (y, x)) * hc + (1 / 4 * star (Ψ (y, x)) * Ψ' (y, x)) * he

private lemma camp_sum (Ψ Ψ' : X × X → ℂ) :
    ∑ o, star (camp Ψ o) * camp Ψ' o = ∑ v, star (Ψ v) * Ψ' v := by
  have h1 : ∑ o : Bool × Bool × X × X, star (camp Ψ o) * camp Ψ' o =
      ∑ a : Bool, ∑ p : X × X, ∑ s : Bool,
        star (camp Ψ (a, s, p.1, p.2)) * camp Ψ' (a, s, p.1, p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1]
  simp_rw [camp_pair]
  have hswap : ∑ p : X × X, star (Ψ (p.2, p.1)) * Ψ' (p.2, p.1) = ∑ p, star (Ψ p) * Ψ' p :=
    Fintype.sum_equiv (Equiv.prodComm X X) _ _ (fun p => rfl)
  rw [Fintype.sum_bool]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hswap]
  ring

private lemma hell_qsample (p q : X → ℝ) : hell p q = norm2 (qsample p - qsample q) := by
  unfold hell norm2
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, qsample]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma part2 (χ : X → ℂ) (p q : X → ℝ) (hχ : IsUnitVec χ) (hp : IsDist p) (hq : IsDist q) :
    hell (R χ p) (R χ q) ≤ hell p q := by
  have hR : ∀ r : X → ℝ, R χ r =
      fun o => norm2 (fun _ : Unit => camp (tensorVec χ (qsample r)) o) ^ 2 := by
    intro r
    funext o
    unfold R
    rw [swapLaw_proj, norm2_sq]
    simp
  rw [hR p, hR q, hell_qsample p q]
  have hsum : ∀ r r' : X → ℝ,
      ∑ o, ∑ _u : Unit, star (camp (tensorVec χ (qsample r)) o) *
        camp (tensorVec χ (qsample r')) o = ∑ x, star (qsample r x) * qsample r' x := by
    intro r r'
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [camp_sum]
    exact tens_inner χ hχ (qsample r) (qsample r')
  apply key (fun o _ => camp (tensorVec χ (qsample p)) o)
    (fun o _ => camp (tensorVec χ (qsample q)) o) (qsample p) (qsample q)
  · simp_rw [sq_norm_eq_re]
    rw [← Complex.re_sum]
    simp_rw [← Complex.re_sum]
    rw [hsum p p]
  · simp_rw [sq_norm_eq_re]
    simp_rw [← Complex.re_sum]
    rw [hsum q q]
  · rw [hsum p q]

end swap2

/-- **Lemma 5.7**, arXiv:2609.30253v1, p. 22. Fix a target state `|χ⟩` and reference states `|b⟩, |c⟩`,
and a measurement on the target and reference registers, given by measurement operators `M_z`
with `Σ_z M_z† M_z = I`. With `P_{χ,b}(z) = ‖M_z(|χ⟩|b⟩)‖²`, `H(P_{χ,b}, P_{χ,c}) ≤ ‖|b⟩ − |c⟩‖₂` (28).
In particular, for distributions `p, q`, `H(R_{χ,p}, R_{χ,q}) ≤ H(p, q)`. -/
theorem solution :
    (∀ {T Rf Zo : Type} [Fintype T] [DecidableEq T] [Fintype Rf] [DecidableEq Rf] [Fintype Zo]
      (Mz : Zo → Matrix (T × Rf) (T × Rf) ℂ), ∑ z, (Mz z)ᴴ * Mz z = 1 →
      ∀ (χ : T → ℂ) (b c : Rf → ℂ), IsUnitVec χ → IsUnitVec b → IsUnitVec c →
        hell (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * b p.2) ^ 2)
          (fun z => norm2 (Mz z *ᵥ fun p => χ p.1 * c p.2) ^ 2) ≤ norm2 (b - c)) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (χ : X → ℂ) (p q : X → ℝ),
      IsUnitVec χ → IsDist p → IsDist q → hell (R χ p) (R χ q) ≤ hell p q) :=
  ⟨fun Mz hM χ b c hχ hb hc => part1 Mz hM χ b c hχ hb hc,
    fun χ p q hχ hp hq => part2 χ p q hχ hp hq⟩
