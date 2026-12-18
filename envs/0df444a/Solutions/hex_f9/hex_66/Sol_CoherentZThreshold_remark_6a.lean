-- Prove2me | solution 1 for CoherentZThreshold.remark_6a
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:45:54.208649+00:00
-- url     : https://prove2.me/submissions/c8b43b3e-3638-4748-82f6-76335d09b509

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

open CoherentZThreshold

namespace CZ6

lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma one_ne_zero2 : (1 : ZMod 2) ≠ 0 := by decide

lemma one_add_one2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, one_ne_zero2, one_add_one2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero2]

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero2]

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by simp [sgn]

lemma sgn_dot_add_left {N : ℕ} (a b c : F2Vec N) : sgn ((a + b) ⬝ᵥ c) = sgn (a ⬝ᵥ c) * sgn (b ⬝ᵥ c) := by
  rw [add_dotProduct, sgn_add]

/-- Character sum over `𝔽₂^N`. -/
lemma sum_sgn {N : ℕ} (w : F2Vec N) :
    ∑ y : F2Vec N, sgn (w ⬝ᵥ y) = if w = 0 then (2 : ℂ) ^ N else 0 := by
  have hprod : ∀ y : F2Vec N, sgn (w ⬝ᵥ y) = ∏ j, sgn (w j * y j) := by
    intro y
    unfold dotProduct
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp [sgn]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j t => sgn (w j * t))]
  split_ifs with hw
  · subst hw
    simp [sgn]
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have : w j = 1 := (zmod2_cases (w j)).resolve_left hj
    have hsum : ∑ t : ZMod 2, sgn (w j * t) = sgn (w j * 0) + sgn (w j * 1) := by
      rw [univ_zmod2, Finset.sum_pair (Ne.symm one_ne_zero2)]
    rw [hsum, this]
    simp [sgn, one_ne_zero2]


variable {n mX mZ k : ℕ}

/-- The codeword `α O_X + y H_X`. -/
def cw (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) : F2Vec n := α ᵥ* C.OX + y ᵥ* C.HX

lemma cw_OZ (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) : cw C α y ᵥ* C.OZᵀ = α := by
  unfold cw
  rw [add_vecMul, vecMul_vecMul, vecMul_vecMul, C.OX_OZ, vecMul_one]
  have : C.HX * C.OZᵀ = 0 := by
    have h := congrArg Matrix.transpose C.OZ_HX
    rwa [transpose_mul, transpose_transpose, transpose_zero] at h
  rw [this, vecMul_zero, add_zero]

lemma cw_inj (C : CSSCode n mX mZ k) {α α' : F2Vec k} {y y' : F2Vec mX}
    (h : cw C α y = cw C α' y') : α = α' ∧ y = y' := by
  have hα : α = α' := by rw [← cw_OZ C α y, h, cw_OZ]
  refine ⟨hα, ?_⟩
  subst hα
  unfold cw at h
  have h2 : (y - y') ᵥ* C.HX = 0 := by
    rw [sub_vecMul, sub_eq_zero]
    exact add_left_cancel h
  have hli := Fintype.linearIndependent_iff.mp C.HX_indep (y - y') (by
    rw [← h2]
    ext j
    simp [vecMul, dotProduct, Finset.sum_apply, mul_comm])
  funext i
  have := hli i
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this

noncomputable def cc (k mX : ℕ) : ℂ := ((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹

lemma cc_sq (k mX : ℕ) : cc k mX * cc k mX = ((2 : ℂ) ^ (k + mX))⁻¹ := by
  unfold cc
  have h2 : ∀ m : ℕ, ((Real.sqrt 2 ^ m : ℝ) : ℂ) * ((Real.sqrt 2 ^ m : ℝ) : ℂ) = (2 : ℂ) ^ m := by
    intro m
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have : ((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 ^ k : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 ^ mX : ℝ) : ℂ)⁻¹) =
      (((Real.sqrt 2 ^ k : ℝ) : ℂ) * ((Real.sqrt 2 ^ k : ℝ) : ℂ))⁻¹ *
        (((Real.sqrt 2 ^ mX : ℝ) : ℂ) * ((Real.sqrt 2 ^ mX : ℝ) : ℂ))⁻¹ := by
    rw [mul_inv, mul_inv]; ring
  rw [this, h2, h2, pow_add, mul_inv]

lemma star_cc (k mX : ℕ) : star (cc k mX) = cc k mX := by
  unfold cc
  simp [Complex.conj_ofReal]

lemma ketSX_apply (C : CSSCode n mX mZ k) (s : F2Vec mX) (u : F2Vec k) (b : F2Vec n) :
    ketSX C s u b = cc k mX * ∑ α, ∑ y, if b = cw C α y then sgn (α ⬝ᵥ u + s ⬝ᵥ y) else 0 := by
  unfold ketSX ketSZ cc ket
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [sgn_add]
  have hps : (Pi.single (M := fun _ : F2Vec n => ℂ) (α ᵥ* C.OX + y ᵥ* C.HX) 1) b =
      if b = cw C α y then 1 else 0 := by
    rw [Pi.single_apply]; rfl
  rw [hps]
  split_ifs <;> ring

lemma ketSX_cw (C : CSSCode n mX mZ k) (α : F2Vec k) (y : F2Vec mX) :
    ketSX C 0 0 (cw C α y) = cc k mX := by
  rw [ketSX_apply]
  rw [Finset.sum_eq_single α, Finset.sum_eq_single y]
  · simp [sgn]
  · intro y' _ hy'
    rw [if_neg]
    intro h; exact hy' (cw_inj C h).2.symm
  · simp
  · intro α' _ hα'
    refine Finset.sum_eq_zero (fun y' _ => ?_)
    rw [if_neg]
    intro h; exact hα' (cw_inj C h).1.symm
  · simp

/-- Eq. (89): the amplitudes in terms of the phases `f_α(y)`. -/
lemma amp_eq (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u = ((2 : ℂ) ^ (k + mX))⁻¹ *
      ∑ α, ∑ y, sgn (α ⬝ᵥ u + s ⬝ᵥ y) * fPhase C θ α y := by
  unfold amp
  simp only [dotProduct, Pi.star_apply, Utheta, mulVec_diagonal]
  simp_rw [ketSX_apply C s u]
  simp only [star_mul', star_cc, star_sum, apply_ite star, star_sgn, star_zero]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (cw C α y)]
  · rw [if_pos rfl, ketSX_cw, ← cc_sq]
    unfold fPhase Utheta
    simp only [diagonal_apply_eq]
    unfold cw
    simp only [dotProduct]
    ring
  · intro b _ hb
    rw [if_neg hb]; ring
  · simp


lemma two_eq_zero2 : (2 : ZMod 2) = 0 := by decide

lemma add_self2 {N : ℕ} (a : F2Vec N) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h]
  · simp
  · exact one_add_one2

lemma add_eq_zero_iff2 {N : ℕ} (u v : F2Vec N) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [add_assoc, add_self2] using this
  · rintro rfl; exact add_self2 u


/-- Single-qubit error amplitude. -/
noncomputable def a1 (θ : ℝ) (t : ZMod 2) : ℂ := if t = 0 then (Real.cos θ : ℂ) else Complex.I * (Real.sin θ : ℂ)

lemma errAmp_eq (θ : Fin n → ℝ) (e : F2Vec n) : errAmp θ e = ∏ j, a1 (θ j) (e j) := rfl

lemma norm_a1_sum (θ : ℝ) (b : ZMod 2) :
    ∑ t : ZMod 2, ‖a1 θ t‖ * ‖a1 θ (t + b)‖ = if b = 0 then 1 else |Real.sin (2 * θ)| := by
  have hs : ∀ g : ZMod 2 → ℝ, ∑ t : ZMod 2, g t = g 0 + g 1 := by
    intro g; rw [univ_zmod2, Finset.sum_pair (Ne.symm one_ne_zero2)]
  rw [hs]
  rcases zmod2_cases b with rfl | rfl
  · simp only [add_zero, if_true]
    unfold a1
    simp only [if_true, one_ne_zero2, if_false, Complex.norm_real, norm_mul, Complex.norm_I,
      one_mul, Real.norm_eq_abs]
    rw [← sq, ← sq, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  · rw [if_neg one_ne_zero2]
    unfold a1
    simp only [zero_add, one_add_one2, if_true, one_ne_zero2, if_false, Complex.norm_real,
      norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
    rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]
    ring

/-- Eq. (87). -/
lemma part3 (θ : Fin n → ℝ) (c : F2Vec n) :
    ∑ e : F2Vec n, ‖errAmp θ e * errAmp θ (e + c)‖ = ∏ j ∈ supp c, |Real.sin (2 * θ j)| := by
  have h1 : ∀ e : F2Vec n, ‖errAmp θ e * errAmp θ (e + c)‖ =
      ∏ j, (‖a1 (θ j) (e j)‖ * ‖a1 (θ j) (e j + c j)‖) := by
    intro e
    rw [errAmp_eq, errAmp_eq, norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j t => ‖a1 (θ j) t‖ * ‖a1 (θ j) (t + c j)‖)]
  simp_rw [norm_a1_sum]
  unfold supp
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rcases zmod2_cases (c j) with h | h <;> rw [h]
  · simp [one_ne_zero2.symm]
  · simp [one_ne_zero2]


lemma prod_sgn {N : ℕ} (x : Fin N → ZMod 2) : ∏ j, sgn (x j) = sgn (∑ j, x j) := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, sgn_add, ih]

lemma exp_sgn (θ : ℝ) (t : ZMod 2) :
    Complex.exp (Complex.I * (θ : ℂ) * sgn t) = ∑ b : ZMod 2, a1 θ b * sgn (b * t) := by
  rw [univ_zmod2, Finset.sum_pair (Ne.symm one_ne_zero2)]
  unfold a1
  rcases zmod2_cases t with rfl | rfl
  · simp only [sgn, mul_zero, if_true, one_ne_zero2, if_false, mul_one]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    push_cast; ring
  · simp only [sgn, one_ne_zero2, if_false, mul_one, if_true, zero_mul]
    rw [show Complex.I * (θ : ℂ) * -1 = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring

lemma fPhase_expand (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (α : F2Vec k) (y : F2Vec mX) :
    fPhase C θ α y = ∑ e : F2Vec n, errAmp θ e * sgn (e ⬝ᵥ cw C α y) := by
  unfold fPhase Utheta
  rw [diagonal_apply_eq]
  simp_rw [exp_sgn]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.prod_mul_distrib, prod_sgn]
  rfl

lemma dot_cw (C : CSSCode n mX mZ k) (e : F2Vec n) (α : F2Vec k) (y : F2Vec mX) :
    e ⬝ᵥ cw C α y = α ⬝ᵥ (C.OX *ᵥ e) + y ⬝ᵥ (C.HX *ᵥ e) := by
  unfold cw
  rw [dotProduct_add, dotProduct_comm e, dotProduct_comm e, ← dotProduct_mulVec,
    ← dotProduct_mulVec]

/-- Eqs. (84)–(85). -/
lemma part1 (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (s : F2Vec mX) (u : F2Vec k) :
    amp C θ s u =
      ∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u), errAmp θ e := by
  rw [amp_eq, Finset.sum_filter]
  simp_rw [fPhase_expand, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun α _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have h2 : ∀ (α : F2Vec k) (y : F2Vec mX), ((2 : ℂ) ^ (k + mX))⁻¹ *
      (sgn (α ⬝ᵥ u + s ⬝ᵥ y) * (errAmp θ e * sgn (e ⬝ᵥ cw C α y))) =
      ((2 : ℂ) ^ (k + mX))⁻¹ * errAmp θ e *
        (sgn ((u + C.OX *ᵥ e) ⬝ᵥ α) * sgn ((s + C.HX *ᵥ e) ⬝ᵥ y)) := by
    intro α y
    have : sgn (α ⬝ᵥ u + s ⬝ᵥ y) * sgn (e ⬝ᵥ cw C α y) =
        sgn ((u + C.OX *ᵥ e) ⬝ᵥ α) * sgn ((s + C.HX *ᵥ e) ⬝ᵥ y) := by
      rw [dot_cw, ← sgn_add, ← sgn_add]
      congr 1
      simp only [add_dotProduct, dotProduct_comm u, dotProduct_comm (C.OX *ᵥ e),
        dotProduct_comm s, dotProduct_comm (C.HX *ᵥ e)]
      ring
    rw [← this]; ring
  simp_rw [h2]
  have h3 : ∑ α : F2Vec k, ∑ y : F2Vec mX, ((2 : ℂ) ^ (k + mX))⁻¹ * errAmp θ e *
      (sgn ((u + C.OX *ᵥ e) ⬝ᵥ α) * sgn ((s + C.HX *ᵥ e) ⬝ᵥ y)) =
      ((2 : ℂ) ^ (k + mX))⁻¹ * errAmp θ e * ((∑ α : F2Vec k, sgn ((u + C.OX *ᵥ e) ⬝ᵥ α)) *
        ∑ y : F2Vec mX, sgn ((s + C.HX *ᵥ e) ⬝ᵥ y)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Finset.mul_sum]
  rw [h3, sum_sgn, sum_sgn]
  simp only [add_eq_zero_iff2]
  by_cases hs : s = C.HX *ᵥ e <;> by_cases hu : u = C.OX *ᵥ e
  · subst hs; subst hu
    simp only [if_true, and_self, pow_add]
    field_simp
  · simp [hu, Ne.symm hu]
  · simp [hs, Ne.symm hs]
  · simp [hu, Ne.symm hu]


lemma pair_le (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (u v : F2Vec k) :
    pairOverlap C θ u v ≤ ∑ e : F2Vec n, ∑ e' : F2Vec n,
      (if C.HX *ᵥ e = C.HX *ᵥ e' ∧ C.OX *ᵥ e = u ∧ C.OX *ᵥ e' = v then
        ‖errAmp θ e * errAmp θ e'‖ else 0) := by
  unfold pairOverlap
  have hs : ∀ s : F2Vec mX, ‖amp C θ s u * amp C θ s v‖ ≤ ∑ e : F2Vec n, ∑ e' : F2Vec n,
      (if (C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u) ∧ (C.HX *ᵥ e' = s ∧ C.OX *ᵥ e' = v) then
        ‖errAmp θ e * errAmp θ e'‖ else 0) := by
    intro s
    rw [part1, part1, norm_mul]
    calc ‖∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u), errAmp θ e‖ *
          ‖∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = v), errAmp θ e‖
        ≤ (∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u), ‖errAmp θ e‖) *
          (∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = v), ‖errAmp θ e‖) :=
          mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg _)
            (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := by
          rw [Finset.sum_mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_filter]
          by_cases he : C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u
          · rw [if_pos he]
            refine Finset.sum_congr rfl (fun e' _ => ?_)
            by_cases he' : C.HX *ᵥ e' = s ∧ C.OX *ᵥ e' = v
            · rw [if_pos he', if_pos ⟨he, he'⟩, norm_mul]
            · rw [if_neg he', if_neg (fun h => he' h.2)]
          · rw [if_neg he]
            symm
            refine Finset.sum_eq_zero (fun e' _ => ?_)
            rw [if_neg (fun h => he h.1)]
  refine (Finset.sum_le_sum (fun s _ => hs s)).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  rw [Finset.sum_eq_single (C.HX *ᵥ e)]
  · by_cases h : C.HX *ᵥ e = C.HX *ᵥ e' ∧ C.OX *ᵥ e = u ∧ C.OX *ᵥ e' = v
    · rw [if_pos ⟨⟨rfl, h.2.1⟩, ⟨h.1.symm, h.2.2⟩⟩, if_pos h]
    · rw [if_neg, if_neg h]
      rintro ⟨⟨-, h1⟩, ⟨h2, h3⟩⟩
      exact h ⟨h2.symm, h1, h3⟩
  · intro s' _ hs'
    rw [if_neg]
    rintro ⟨⟨h1, -⟩, -⟩
    exact hs' h1.symm
  · simp

lemma part2a (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) :
    1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2 ≤
      1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
          C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.sum_le_sum (fun p _ => pair_le C θ p.1 p.2)).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  rw [Finset.sum_filter]
  have hc : (C.HX *ᵥ (e + e') = 0 ∧ C.OX *ᵥ (e + e') ≠ 0) ↔
      (C.HX *ᵥ e = C.HX *ᵥ e' ∧ C.OX *ᵥ e ≠ C.OX *ᵥ e') := by
    rw [mulVec_add, mulVec_add, add_eq_zero_iff2, Ne, add_eq_zero_iff2]
  simp only [hc]
  by_cases h : C.HX *ᵥ e = C.HX *ᵥ e' ∧ C.OX *ᵥ e ≠ C.OX *ᵥ e'
  · rw [if_pos h, Finset.sum_eq_single (C.OX *ᵥ e, C.OX *ᵥ e')]
    · rw [if_pos h.2, if_pos ⟨h.1, rfl, rfl⟩]
    · intro p _ hp
      by_cases hp2 : p.1 ≠ p.2
      · rw [if_pos hp2, if_neg]
        rintro ⟨-, h1, h2⟩
        exact hp (Prod.ext h1.symm h2.symm)
      · rw [if_neg hp2]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    by_cases hp2 : p.1 ≠ p.2
    · rw [if_pos hp2, if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨h1, by rw [h2, h3]; exact hp2⟩
    · rw [if_neg hp2]


lemma part2b (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) :
    1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
        C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ =
      1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
        ∏ j ∈ supp c, |Real.sin (2 * θ j)| := by
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  simp_rw [← part3]
  have h1 : ∀ e : F2Vec n, ∑ e' : F2Vec n, (if C.HX *ᵥ (e + e') = 0 ∧ C.OX *ᵥ (e + e') ≠ 0 then
      ‖errAmp θ e * errAmp θ e'‖ else 0) = ∑ c : F2Vec n, (if C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0 then
      ‖errAmp θ e * errAmp θ (e + c)‖ else 0) := by
    intro e
    rw [← Equiv.sum_comp (Equiv.addLeft e)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [Equiv.coe_addLeft, ← add_assoc, add_self2, zero_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs with h
  · rfl
  · simp

lemma wt_add_le {N : ℕ} (a b : F2Vec N) : wt (a + b) ≤ wt a + wt b := by
  unfold wt
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro j hj
  unfold supp at hj ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hj ⊢
  rcases zmod2_cases (a j) with h | h
  · rw [h, zero_add] at hj; exact Or.inr hj
  · exact Or.inl h

lemma wt_sum_le {N m : ℕ} (h : Fin m → F2Vec N) (S : Finset (Fin m)) :
    wt (∑ i ∈ S, h i) ≤ ∑ i ∈ S, wt (h i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold wt supp
    simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma mulVec_fsum {m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) {ι : Type} (S : Finset ι)
    (v : ι → (Fin n → ZMod 2)) : M *ᵥ (∑ i ∈ S, v i) = ∑ i ∈ S, M *ᵥ v i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

lemma HX_HZ (C : CSSCode n mX mZ k) (i : Fin mZ) : C.HX *ᵥ C.HZ i = 0 := by
  funext j
  have := congrFun (congrFun C.commute i) j
  simp only [mul_apply, transpose_apply, Matrix.zero_apply] at this
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

lemma OX_HZ' (C : CSSCode n mX mZ k) (i : Fin mZ) : C.OX *ᵥ C.HZ i = 0 := by
  funext j
  have := congrFun (congrFun C.OX_HZ j) i
  simp only [mul_apply, transpose_apply, Matrix.zero_apply] at this
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rw [← this]

lemma exists_min_logical (C : CSSCode n mX mZ k) (hk : 1 ≤ k) :
    ∃ c₀ : F2Vec n, C.HX *ᵥ c₀ = 0 ∧ C.OX *ᵥ c₀ ≠ 0 ∧ wt c₀ = C.dZ := by
  have hne : {w : ℕ | ∃ e : F2Vec n, C.HX *ᵥ e = 0 ∧ C.OX *ᵥ e ≠ 0 ∧ w = wt e}.Nonempty := by
    refine ⟨wt (C.OZ ⟨0, hk⟩), C.OZ ⟨0, hk⟩, ?_, ?_, rfl⟩
    · funext j
      have := congrFun (congrFun C.OZ_HX ⟨0, hk⟩) j
      simp only [mul_apply, transpose_apply, Matrix.zero_apply] at this
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    · intro h0
      have h1 := congrFun h0 ⟨0, hk⟩
      have := congrFun (congrFun C.OX_OZ ⟨0, hk⟩) ⟨0, hk⟩
      simp only [mul_apply, transpose_apply, Matrix.one_apply_eq] at this
      simp only [mulVec, dotProduct, Pi.zero_apply] at h1
      rw [h1] at this
      exact zero_ne_one this
  obtain ⟨c₀, h1, h2, h3⟩ := Nat.sInf_mem hne
  exact ⟨c₀, h1, h2, h3.symm⟩

lemma part4a (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i)) ≤
      1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
        t ^ wt c := by
  obtain ⟨c₀, hc1, hc2, hc3⟩ := exists_min_logical C hk
  set rv : Fin mZ → F2Vec n := fun i => fun j => C.HZ i j with hrv
  have hrvHX : ∀ i, C.HX *ᵥ rv i = 0 := fun i => HX_HZ C i
  have hrvOX : ∀ i, C.OX *ᵥ rv i = 0 := fun i => OX_HZ' C i
  set φ : Finset (Fin mZ) → F2Vec n := fun S => c₀ + ∑ i ∈ S, rv i with hφ
  have hφL : ∀ S, C.HX *ᵥ φ S = 0 ∧ C.OX *ᵥ φ S ≠ 0 := by
    intro S
    have h1 : C.HX *ᵥ (∑ i ∈ S, rv i) = 0 := by
      rw [mulVec_fsum]; exact Finset.sum_eq_zero (fun i _ => hrvHX i)
    have h2 : C.OX *ᵥ (∑ i ∈ S, rv i) = 0 := by
      rw [mulVec_fsum]; exact Finset.sum_eq_zero (fun i _ => hrvOX i)
    simp only [hφ]
    rw [mulVec_add, mulVec_add, h1, h2, add_zero, add_zero]
    exact ⟨hc1, hc2⟩
  have hcoef : ∀ S : Finset (Fin mZ), ∑ i ∈ S, rv i =
      ∑ i, (if i ∈ S then (1 : ZMod 2) else 0) • C.HZ i := by
    intro S
    have := Finset.sum_subset (Finset.subset_univ S)
      (f := fun i => (if i ∈ S then (1 : ZMod 2) else 0) • C.HZ i) (fun i _ hi => by simp [hi])
    rw [← this]
    exact Finset.sum_congr rfl (fun i hi => by simp only [hi, if_true, one_smul]; rfl)
  have hφinj : Function.Injective φ := by
    intro S T hST
    simp only [hφ, add_right_inj] at hST
    rw [hcoef, hcoef] at hST
    have hlin := Fintype.linearIndependent_iff.mp C.HZ_indep
      (fun i => (if i ∈ S then (1 : ZMod 2) else 0) - (if i ∈ T then 1 else 0)) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hST, sub_self])
    ext i
    have := hlin i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [one_ne_zero2]
  have hwt : ∀ S, t ^ C.dZ * ∏ i ∈ S, t ^ wt (C.HZ i) ≤ t ^ wt (φ S) := by
    intro S
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    apply pow_le_pow_of_le_one ht0 ht1
    rw [← hc3]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left (wt_sum_le rv S) _)
  have hsub : Finset.univ.image φ ⊆
      Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0) := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨S, -, rfl⟩ := hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hφL S
  calc t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i))
      = 1 / 2 * ∑ S : Finset (Fin mZ), t ^ C.dZ * ∏ i ∈ S, t ^ wt (C.HZ i) := by
        rw [Finset.prod_one_add, Finset.powerset_univ, ← Finset.mul_sum]
        ring
    _ ≤ 1 / 2 * ∑ S : Finset (Fin mZ), t ^ wt (φ S) := by
        gcongr with S
        exact hwt S
    _ = 1 / 2 * ∑ c ∈ Finset.univ.image φ, t ^ wt c := by
        rw [Finset.sum_image (fun S _ T _ h => hφinj h)]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg ht0 _)

lemma part4b (C : CSSCode n mX mZ k) (r c' : ℕ) (hq : C.IsQLDPC r c') (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    t ^ C.dZ / 2 * (1 + t ^ r) ^ mZ ≤ t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (1 + t ^ r) ^ mZ = ∏ _i : Fin mZ, (1 + t ^ r) by simp]
  apply Finset.prod_le_prod (fun i _ => by positivity)
  intro i _
  have hw : wt (C.HZ i) ≤ r := by
    have := hq.2.1 i
    unfold rowWt at this
    unfold wt supp
    convert this using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (C.HZ i j) with h | h <;> rw [h] <;> simp [one_ne_zero2]
  have := pow_le_pow_of_le_one ht0 ht1 hw
  linarith

end CZ6

/-- **Remark (Sec. VI A), Eqs. (84)–(88)** (p. 9).
(84)–(85) `A_{s,u} = Σ_{e : eH_Xᵀ = s, eO_Xᵀ = u} a_e`;
(86) `½ Σ_{u≠v} B_{u,v} ≤ ½ Σ_{e,e' : (e+e')H_Xᵀ = 0, (e+e')O_Xᵀ ≠ 0} |a_e a_e'|
      = ½ Σ_{c : cH_Xᵀ = 0, cO_Xᵀ ≠ 0} ∏_{j : c_j = 1} |sin 2θ_j|`;
(87) `Σ_e |a_e a_{e+c}| = ∏_{j : c_j = 1} |sin 2θ_j|` for every `c`;
(88) for an `(r, c)`-QLDPC code with `k ≥ 1` and all angles equal to a fixed `θ₀ ≠ 0`, with
`t = |sin 2θ₀|`: `½ Σ_{c : cH_Xᵀ = 0, cO_Xᵀ ≠ 0} t^{wt(c)} ≥ (t^{d_Z}/2) ∏_i (1 + t^{wt(h_Z^(i))})
≥ (t^{d_Z}/2)(1 + t^r)^{m_Z}`. -/
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ s u, amp C θ s u =
      ∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u), errAmp θ e) ∧
    (1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2 ≤
        1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
            C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ ∧
      1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
            C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ =
        1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
          ∏ j ∈ supp c, |Real.sin (2 * θ j)|) ∧
    (∀ c : F2Vec n, ∑ e : F2Vec n, ‖errAmp θ e * errAmp θ (e + c)‖ =
      ∏ j ∈ supp c, |Real.sin (2 * θ j)|) ∧
    (∀ r c' : ℕ, C.IsQLDPC r c' → 1 ≤ k → ∀ θ₀ : ℝ, θ₀ ≠ 0 → (∀ j, θ j = θ₀) →
      ∀ t : ℝ, t = |Real.sin (2 * θ₀)| →
        t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i)) ≤
            1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
              t ^ wt c ∧
          t ^ C.dZ / 2 * (1 + t ^ r) ^ mZ ≤ t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i))) := by
  refine ⟨fun s u => CZ6.part1 C θ s u, ⟨CZ6.part2a C θ, CZ6.part2b C θ⟩, fun c => CZ6.part3 θ c, ?_⟩
  intro r c' hq hk θ₀ _ _ t ht
  have ht0 : 0 ≤ t := by rw [ht]; exact abs_nonneg _
  have ht1 : t ≤ 1 := by rw [ht]; exact Real.abs_sin_le_one _
  exact ⟨CZ6.part4a C hk t ht0 ht1, CZ6.part4b C r c' hq t ht0 ht1⟩
