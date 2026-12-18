-- Prove2me | solution 1 for NoLowDegTest.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:33.938835+00:00
-- url     : https://prove2.me/submissions/179129ce-8d9c-4f99-86ec-2219ebbcbc4b

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_lemma_2_3

open Polynomial in
lemma traceNorm_eq_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq, hA.eq]
  have h2 : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h1, hA.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
      rfl
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hB.roots_charpoly_eq_eigenvalues] at h2
  have h4 := congrArg (fun s => (s.map (fun z : ℂ => Real.sqrt (RCLike.re z))).sum) h2
  simp only [Multiset.map_map, Function.comp_def, RCLike.re_to_complex,
    Complex.ofReal_re] at h4
  simp only [Finset.sum_eq_multiset_sum]
  refine h4.trans ?_
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  exact Real.sqrt_sq_eq_abs _

lemma real_ineq (a b g : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hg0 : 0 ≤ g)
    (hg : g ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)) :
    a - b ≤ Real.sqrt (1 - g ^ 2) := by
  set p := Real.sqrt a with hpdef
  set p' := Real.sqrt (1 - a) with hp'def
  set r := Real.sqrt b with hrdef
  set r' := Real.sqrt (1 - b) with hr'def
  have hp : p ^ 2 = a := Real.sq_sqrt ha0
  have hp' : p' ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hr : r ^ 2 = b := Real.sq_sqrt hb0
  have hr' : r' ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have p0 : 0 ≤ p := Real.sqrt_nonneg _
  have p'0 : 0 ≤ p' := Real.sqrt_nonneg _
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r'0 : 0 ≤ r' := Real.sqrt_nonneg _
  have hid1 : (p * r + p' * r') ^ 2 + (p * r' - p' * r) ^ 2 = 1 := by
    have : (p * r + p' * r') ^ 2 + (p * r' - p' * r) ^ 2 = (p ^ 2 + p' ^ 2) * (r ^ 2 + r' ^ 2) := by
      ring
    rw [this, hp, hp', hr, hr']
    ring
  have hid2 : (p * r' + p' * r) ^ 2 + (p * r - p' * r') ^ 2 = 1 := by
    have : (p * r' + p' * r) ^ 2 + (p * r - p' * r') ^ 2 = (p ^ 2 + p' ^ 2) * (r ^ 2 + r' ^ 2) := by
      ring
    rw [this, hp, hp', hr, hr']
    ring
  have hdiff : a - b = (p * r' - p' * r) * (p * r' + p' * r) := by
    have : a - b = p ^ 2 * (r ^ 2 + r' ^ 2) - r ^ 2 * (p ^ 2 + p' ^ 2) := by
      rw [hp, hp', hr, hr']; ring
    rw [this]; ring
  have hY2 : (p * r' + p' * r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p * r - p' * r')]
  have hg2 : g ^ 2 ≤ (p * r + p' * r') ^ 2 := by
    have h0 : 0 ≤ p * r + p' * r' := by positivity
    exact pow_le_pow_left₀ hg0 hg 2
  have hX : (p * r' - p' * r) ^ 2 * (p * r' + p' * r) ^ 2 ≤ (p * r' - p' * r) ^ 2 := by
    have := sq_nonneg (p * r' - p' * r)
    nlinarith
  have key : (a - b) ^ 2 ≤ 1 - g ^ 2 := by
    rw [hdiff, mul_pow]
    nlinarith
  calc a - b ≤ |a - b| := le_abs_self _
    _ = Real.sqrt ((a - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 - g ^ 2) := Real.sqrt_le_sqrt key

lemma core_ineq {κ : Type*} [Fintype κ] [DecidableEq κ] (α β : κ → ℂ) (T : Finset κ)
    (hα : ∑ i, ‖α i‖ ^ 2 = 1) (hβ : ∑ i, ‖β i‖ ^ 2 = 1) :
    ∑ i, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖β i‖ ^ 2) ≤
      2 * Real.sqrt (1 - ‖∑ i, α i * star (β i)‖ ^ 2) := by
  set a := ∑ i ∈ T, ‖α i‖ ^ 2 with ha
  set b := ∑ i ∈ T, ‖β i‖ ^ 2 with hb
  have hsα : ∑ i ∈ Tᶜ, ‖α i‖ ^ 2 = 1 - a := by
    rw [← hα, ← Finset.sum_add_sum_compl T (fun i => ‖α i‖ ^ 2)]
    ring
  have hsβ : ∑ i ∈ Tᶜ, ‖β i‖ ^ 2 = 1 - b := by
    rw [← hβ, ← Finset.sum_add_sum_compl T (fun i => ‖β i‖ ^ 2)]
    ring
  have hLHS : ∑ i, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖β i‖ ^ 2) = 2 * (a - b) := by
    rw [← Finset.sum_add_sum_compl T]
    have e1 : ∑ i ∈ T, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖β i‖ ^ 2) = a - b := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos hi, one_mul]), Finset.sum_sub_distrib]
    have e2 : ∑ i ∈ Tᶜ, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖β i‖ ^ 2) =
        -((1 - a) - (1 - b)) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (Finset.mem_compl.mp hi)]),
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsα, hsβ]
      ring
    rw [e1, e2]
    ring
  rw [hLHS]
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => by positivity)
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun i _ => by positivity)
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ i ∈ Tᶜ, ‖α i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ ∑ i ∈ Tᶜ, ‖β i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  set g := ‖∑ i, α i * star (β i)‖ with hgdef
  have hg : g ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
    calc g ≤ ∑ i, ‖α i * star (β i)‖ := norm_sum_le _ _
      _ = ∑ i, ‖α i‖ * ‖β i‖ := by simp
      _ = ∑ i ∈ T, ‖α i‖ * ‖β i‖ + ∑ i ∈ Tᶜ, ‖α i‖ * ‖β i‖ :=
          (Finset.sum_add_sum_compl T _).symm
      _ ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
          apply add_le_add
          · exact Real.sum_mul_le_sqrt_mul_sqrt T _ _
          · rw [← hsα, ← hsβ]
            exact Real.sum_mul_le_sqrt_mul_sqrt Tᶜ _ _
  have := real_ineq a b g ha0 ha1 hb0 hb1 (norm_nonneg _) hg
  linarith

end P2M_lemma_2_3

open P2M_lemma_2_3

theorem solution {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD1 : ∑ x, D x = 1) :
    nu D ≤ Real.sqrt (1 - ∑ x, D x ^ 2) := by
  classical
  have hA : (nuMatrix D).IsHermitian := by
    ext i j
    simp only [nuMatrix, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp [mul_comm]
  unfold nu
  rw [traceNorm_eq_sum_abs _ hA]
  set lam := hA.eigenvalues with hlam
  set U : Matrix X X ℂ := (hA.eigenvectorUnitary : Matrix X X ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hcomp : ∀ x y, ∑ i, U y i * star (U x i) = if y = x then 1 else 0 := by
    intro x y
    have := congrFun (congrFun hUU y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  set s : X → ℂ := fun x => ((Real.sqrt (D x) : ℝ) : ℂ) with hs
  set α : X → ℂ := fun i => ∑ x, s x * U x i with hα
  have hlam_eq : ∀ i, lam i = ‖α i‖ ^ 2 - ∑ x, D x * ‖U x i‖ ^ 2 := by
    intro i
    rw [hlam, hA.eigenvalues_eq i]
    change RCLike.re (∑ x, star (U x i) * ∑ y,
      (((Real.sqrt (D x) : ℝ) : ℂ) * ((Real.sqrt (D y) : ℝ) : ℂ) -
        if x = y then ((D x : ℝ) : ℂ) else 0) * U y i) = _
    have hsx : ∀ x, star (s x) = s x := fun x => by rw [hs]; simp
    have e : ∑ x, star (U x i) * ∑ y,
        (((Real.sqrt (D x) : ℝ) : ℂ) * ((Real.sqrt (D y) : ℝ) : ℂ) -
          if x = y then ((D x : ℝ) : ℂ) else 0) * U y i =
        star (α i) * α i - ∑ x, ((D x : ℝ) : ℂ) * (star (U x i) * U x i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      congr 1
      · rw [hα]
        simp only [star_sum, star_mul', hsx, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hs]
        ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        ring
    rw [e, RCLike.re_to_complex, Complex.sub_re, Complex.re_sum]
    congr 1
    · rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul']
      norm_cast
  have hsx : ∀ x, star (s x) = s x := fun x => by rw [hs]; simp
  have hss : ∀ x, s x * s x = ((D x : ℝ) : ℂ) := by
    intro x
    rw [hs]
    simp only
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hD0 x)]
  -- Parseval-type identity from `U U† = 1`
  have hpars : ∀ a b : X → ℂ,
      ∑ i, (∑ x, a x * star (U x i)) * (∑ y, b y * U y i) = ∑ x, a x * b x := by
    intro a b
    calc ∑ i, (∑ x, a x * star (U x i)) * (∑ y, b y * U y i)
        = ∑ i, ∑ x, ∑ y, a x * b y * (U y i * star (U x i)) := by
          simp only [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = ∑ x, ∑ y, ∑ i, a x * b y * (U y i * star (U x i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, a x * b y * ∑ i, U y i * star (U x i) := by
          simp only [Finset.mul_sum]
      _ = ∑ x, a x * b x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_congr rfl fun y _ => by rw [hcomp x y]]
          simp
  have hα1 : ∑ i, ‖α i‖ ^ 2 = 1 := by
    have h : ((∑ i, ‖α i‖ ^ 2 : ℝ) : ℂ) = ∑ i, star (α i) * α i := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    have h2 : ∑ i, star (α i) * α i = 1 := by
      have e : ∀ i, star (α i) = ∑ x, s x * star (U x i) := by
        intro i
        rw [hα]
        simp only [star_sum, star_mul', hsx]
      simp only [e]
      rw [hα]
      simp only
      rw [hpars s s]
      simp only [hss]
      exact_mod_cast hD1
    exact_mod_cast h.trans h2
  have hβ : ∀ x, ∑ i, ‖U x i‖ ^ 2 = 1 := by
    intro x
    have h : ((∑ i, ‖U x i‖ ^ 2 : ℝ) : ℂ) = ∑ i, U x i * star (U x i) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
    have h2 := hcomp x x
    rw [if_pos rfl] at h2
    exact_mod_cast h.trans h2
  have hinner : ∀ x, ∑ i, α i * star (U x i) = s x := by
    intro x
    rw [hα]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ y, ∑ i, s y * U y i * star (U x i) = s y * ∑ i, U y i * star (U x i) := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [e, hcomp]
    simp
  -- signs of the eigenvalues
  set T : Finset X := Finset.univ.filter (fun i => 0 ≤ lam i) with hT
  have habs : ∑ i, |lam i| = ∑ i, (if i ∈ T then (1 : ℝ) else -1) * lam i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ lam i
    · rw [if_pos (by rw [hT]; simp [h]), one_mul, abs_of_nonneg h]
    · rw [if_neg (by rw [hT]; simp [h]), abs_of_neg (lt_of_not_ge h)]
      ring
  have hswap : ∑ i, (if i ∈ T then (1 : ℝ) else -1) * lam i =
      ∑ x, D x * ∑ i, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖U x i‖ ^ 2) := by
    simp only [hlam_eq, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hD1, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      ring
  have hper : ∀ x, ∑ i, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖U x i‖ ^ 2) ≤
      2 * Real.sqrt (1 - D x) := by
    intro x
    have h := core_ineq α (fun i => U x i) T hα1 (hβ x)
    rw [hinner x] at h
    have hsn : ‖s x‖ ^ 2 = D x := by
      rw [hs]
      simp only
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hD0 x)]
    rw [hsn] at h
    exact h
  have hDle : ∀ x, D x ≤ 1 := by
    intro x
    rw [← hD1]
    exact Finset.single_le_sum (fun y _ => hD0 y) (Finset.mem_univ x)
  calc (∑ i, |lam i|) / 2
      = (∑ x, D x * ∑ i, (if i ∈ T then (1 : ℝ) else -1) * (‖α i‖ ^ 2 - ‖U x i‖ ^ 2)) / 2 := by
        rw [habs, hswap]
    _ ≤ (∑ x, D x * (2 * Real.sqrt (1 - D x))) / 2 := by
        gcongr with x _
        · exact hD0 x
        · exact hper x
    _ = ∑ x, Real.sqrt (D x) * (Real.sqrt (D x) * Real.sqrt (1 - D x)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have e : Real.sqrt (D x) * (Real.sqrt (D x) * Real.sqrt (1 - D x)) =
            D x * Real.sqrt (1 - D x) := by
          rw [← mul_assoc, Real.mul_self_sqrt (hD0 x)]
        rw [e]
        ring
    _ ≤ Real.sqrt (∑ x, Real.sqrt (D x) ^ 2) *
          Real.sqrt (∑ x, (Real.sqrt (D x) * Real.sqrt (1 - D x)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (1 - ∑ x, D x ^ 2) := by
        have e1 : ∑ x, Real.sqrt (D x) ^ 2 = 1 := by
          rw [← hD1]
          exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hD0 x)
        have e2 : ∑ x, (Real.sqrt (D x) * Real.sqrt (1 - D x)) ^ 2 = 1 - ∑ x, D x ^ 2 := by
          have e3 : ∑ x, (Real.sqrt (D x) * Real.sqrt (1 - D x)) ^ 2 = ∑ x, (D x - D x ^ 2) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_pow, Real.sq_sqrt (hD0 x), Real.sq_sqrt (by linarith [hDle x])]
            ring
          rw [e3, Finset.sum_sub_distrib, hD1]
        rw [e1, e2, Real.sqrt_one, one_mul]
