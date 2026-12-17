-- Prove2me | solution 1 for NotMicrocrypt.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:18:14.457667+00:00
-- url     : https://prove2.me/submissions/f6e6a111-8ca4-42a9-adc6-d9c6aec830bc

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private lemma sq_norm_eq_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re] <;> ring

private lemma re_star_mul_le (z w : ℂ) : (star z * w).re ≤ ‖z‖ * ‖w‖ := by
  calc (star z * w).re ≤ ‖star z * w‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_star]

private lemma cs' {V : Type} [Fintype V] (a b : V → ℂ) :
    (∑ v, star (a v) * b v).re ≤ norm2 a * norm2 b := by
  unfold norm2
  calc (∑ v, star (a v) * b v).re = ∑ v, (star (a v) * b v).re := Complex.re_sum _ _
    _ ≤ ∑ v, ‖a v‖ * ‖b v‖ := Finset.sum_le_sum fun v _ => re_star_mul_le _ _
    _ ≤ Real.sqrt (∑ v, ‖a v‖ ^ 2) * Real.sqrt (∑ v, ‖b v‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private lemma norm2_sq {V : Type} [Fintype V] (a : V → ℂ) : norm2 a ^ 2 = ∑ v, ‖a v‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun v _ => sq_nonneg _)

private lemma norm2_nonneg' {V : Type} [Fintype V] (a : V → ℂ) : 0 ≤ norm2 a := Real.sqrt_nonneg _

private lemma re_self {V : Type} [Fintype V] (x : V → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_norm_eq_re]

section vec

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma dot_vecMulVec (x y w : X → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ y) = star (star w ⬝ᵥ x) * (star w ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    star_star]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Cauchy–Schwarz for the form of a positive semidefinite matrix. -/
private lemma psd_cs (E : Matrix X X ℂ) (hE : E.PosSemidef) (x y : X → ℂ) :
    (star x ⬝ᵥ (E *ᵥ y)).re ≤
      Real.sqrt (star x ⬝ᵥ (E *ᵥ x)).re * Real.sqrt (star y ⬝ᵥ (E *ᵥ y)).re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hE
  have hform : ∀ x y : X → ℂ, star x ⬝ᵥ (E *ᵥ y) =
      ∑ i, star (star (v i) ⬝ᵥ x) * (star (v i) ⬝ᵥ y) := by
    intro x y
    rw [hv, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => dot_vecMulVec x y (v i)
  have hself : ∀ x : X → ℂ, (star x ⬝ᵥ (E *ᵥ x)).re =
      ∑ i, ‖star (v i) ⬝ᵥ x‖ ^ 2 := by
    intro x
    rw [hform, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_norm_eq_re]
  rw [hform, hself, hself]
  exact cs' (fun i => star (v i) ⬝ᵥ x) (fun i => star (v i) ⬝ᵥ y)

private lemma psd_re_nonneg (E : Matrix X X ℂ) (hE : E.PosSemidef) (x : X → ℂ) :
    0 ≤ (star x ⬝ᵥ (E *ᵥ x)).re := (Complex.le_def.1 (hE.dotProduct_mulVec_nonneg x)).1

private lemma effect_le (E : Matrix X X ℂ) (hE : IsEffect E) (x : X → ℂ) :
    (star x ⬝ᵥ (E *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  have h := psd_re_nonneg (1 - E) hE.2 x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h
  linarith

/-- `‖E y‖² ≤ ⟨y, E y⟩` for an effect `E`. -/
private lemma effect_sq (E : Matrix X X ℂ) (hE : IsEffect E) (y : X → ℂ) :
    ∑ i, ‖(E *ᵥ y) i‖ ^ 2 ≤ (star y ⬝ᵥ (E *ᵥ y)).re := by
  set z := E *ᵥ y with hz
  have h1 : ∑ i, ‖z i‖ ^ 2 = (star z ⬝ᵥ (E *ᵥ y)).re := by rw [← hz, re_self]
  have h2 := psd_cs E hE.1 z y
  have h3 : (star z ⬝ᵥ (E *ᵥ z)).re ≤ ∑ i, ‖z i‖ ^ 2 := by
    rw [← re_self]; exact effect_le E hE z
  set N := ∑ i, ‖z i‖ ^ 2
  set R := (star y ⬝ᵥ (E *ᵥ y)).re
  have hR : 0 ≤ R := psd_re_nonneg E hE.1 y
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : N ≤ Real.sqrt N * Real.sqrt R := by
    calc N = (star z ⬝ᵥ (E *ᵥ y)).re := h1
      _ ≤ Real.sqrt (star z ⬝ᵥ (E *ᵥ z)).re * Real.sqrt R := h2
      _ ≤ Real.sqrt N * Real.sqrt R :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
  have hs := Real.sq_sqrt hN
  have ht := Real.sq_sqrt hR
  have hs0 := Real.sqrt_nonneg N
  have ht0 := Real.sqrt_nonneg R
  nlinarith [sq_nonneg (Real.sqrt R - Real.sqrt N)]


private lemma dot_swap (x y : X → ℂ) : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma herm_swap (E : Matrix X X ℂ) (hE : E.IsHermitian) (u w : X → ℂ) :
    star u ⬝ᵥ (E *ᵥ w) = star (star w ⬝ᵥ (E *ᵥ u)) := by
  rw [dot_swap, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hE.eq]

private lemma norm_sub_sq' (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star z * w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring

private lemma norm_add_sq' (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star z * w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring

/-- For unit vectors `u, v` and an effect `E`: `⟨v,Ev⟩ − ⟨u,Eu⟩ ≤ √(1 − |⟨v,u⟩|²)`. -/
private lemma pure_bound (E : Matrix X X ℂ) (hE : IsEffect E) (u v : X → ℂ)
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (star v ⬝ᵥ (E *ᵥ v)).re - (star u ⬝ᵥ (E *ᵥ u)).re ≤ Real.sqrt (1 - ‖star v ⬝ᵥ u‖ ^ 2) := by
  set a := star v ⬝ᵥ u with ha
  obtain ⟨ω, hω1, hωa⟩ : ∃ ω : ℂ, star ω * ω = 1 ∧ star ω * a = ((‖a‖ : ℝ) : ℂ) := by
    by_cases h0 : a = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h0)
      have hsa : star a * a = ((‖a‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      have hreal : star ((‖a‖ : ℝ) : ℂ) = ((‖a‖ : ℝ) : ℂ) := Complex.conj_ofReal _
      refine ⟨a / ((‖a‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [star_div₀, hreal, div_mul_div_comm, hsa]
        field_simp
      · rw [star_div₀, hreal, div_mul_eq_mul_div, hsa]
        field_simp
  have hωn : ‖ω‖ ^ 2 = 1 := by
    rw [sq_norm_eq_re, hω1]; simp
  set v' := ω • v with hv'def
  have hv'a : star v' ⬝ᵥ u = ((‖a‖ : ℝ) : ℂ) := by
    rw [hv'def, star_smul, smul_dotProduct, ← ha, smul_eq_mul, hωa]
  have hv'E : star v' ⬝ᵥ (E *ᵥ v') = star v ⬝ᵥ (E *ᵥ v) := by
    rw [hv'def, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, mul_comm ω (star ω), hω1, one_mul]
  have hv'n : ∑ i, ‖v' i‖ ^ 2 = 1 := by
    simp only [hv'def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hωn, one_mul]
    exact hv
  set w := v' + u with hw
  set F := E *ᵥ w - (1 / 2 : ℂ) • w with hF
  -- the identity
  have hid : (star v ⬝ᵥ (E *ᵥ v)).re - (star u ⬝ᵥ (E *ᵥ u)).re = (star (v' - u) ⬝ᵥ F).re := by
    rw [← hv'E, hF, hw]
    have h1 := herm_swap E hE.1.1 u v'
    have h2 := dot_swap u v'
    have h3 := re_self v'
    have h4 := re_self u
    rw [hv'n] at h3
    rw [hu] at h4
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_add, dotProduct_add,
      dotProduct_smul, smul_add, smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re]
    rw [h1, h2]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    norm_num
    rw [h3, h4]
    ring
  -- Cauchy–Schwarz
  have hcs : (star (v' - u) ⬝ᵥ F).re ≤ norm2 (v' - u) * norm2 F := cs' (v' - u) F
  -- the norm of F
  have hFn : norm2 F ^ 2 ≤ (1 / 4) * norm2 w ^ 2 := by
    rw [norm2_sq, norm2_sq]
    have hE2 := effect_sq E hE w
    have hsplit : ∑ i, ‖F i‖ ^ 2 =
        ∑ i, ‖(E *ᵥ w) i‖ ^ 2 + (1 / 4) * ∑ i, ‖w i‖ ^ 2 - (star (E *ᵥ w) ⬝ᵥ w).re := by
      simp only [hF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_sq', norm_mul]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      simp only [Complex.mul_re]
      norm_num
      ring
    have hswap : (star (E *ᵥ w) ⬝ᵥ w).re = (star w ⬝ᵥ (E *ᵥ w)).re := by
      rw [dot_swap (E *ᵥ w) w, Complex.star_def, Complex.conj_re]
    rw [hsplit, hswap]
    linarith
  -- norms of v' ± u
  have hm : norm2 (v' - u) ^ 2 = 2 - 2 * ‖a‖ := by
    rw [norm2_sq]
    simp only [Pi.sub_apply, norm_sub_sq']
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv'n, hu, ← Finset.mul_sum, ← Complex.re_sum]
    have : ∑ i, star (v' i) * u i = star v' ⬝ᵥ u := rfl
    rw [this, hv'a, Complex.ofReal_re]
    ring
  have hp : norm2 w ^ 2 = 2 + 2 * ‖a‖ := by
    rw [norm2_sq, hw]
    simp only [Pi.add_apply, norm_add_sq']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hv'n, hu, ← Finset.mul_sum, ← Complex.re_sum]
    have : ∑ i, star (v' i) * u i = star v' ⬝ᵥ u := rfl
    rw [this, hv'a, Complex.ofReal_re]
    ring
  rw [hid]
  refine hcs.trans ?_
  have hP := norm2_nonneg' (v' - u)
  have hQ := norm2_nonneg' F
  have hW := norm2_nonneg' w
  have : (norm2 (v' - u) * norm2 F) ^ 2 ≤ norm2 (v' - u) ^ 2 * ((1 / 4) * norm2 w ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hFn (sq_nonneg _)
  rw [hm, hp] at this
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg (norm2 (v' - u))]
  have h01 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [Real.le_sqrt (mul_nonneg hP hQ) h01]
  nlinarith [this]

end vec

/-- **Lemma A.5 (Verification with average correctness)**, arXiv:2609.30253v1, p. 56. Let
`ρ_k = |ψ_k⟩⟨ψ_k|` (normalized states on a finite set), and let `E_{k′}` (`0 ≤ E_{k′} ≤ I`) be the
verifier's single-copy acceptance effect for candidate key `k′`. Suppose
`E_{K∼π} Tr(E_K ρ_K) ≥ 1 − ν(n)` (71). If a learning algorithm returns `K′` (joint law `J` of
`(K, K′)` with `K ∼ π`) with fidelity-failure probability at most `δ` at error `ε` and
`TV(L(K′), π) ≤ δ`, then its acceptance probability on a fresh challenge copy,
`E_{(K,K′)∼J} Tr(E_{K′} ρ_K)`, is at least `1 − ν(n) − 2δ − √ε` (72). -/
theorem solution {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
    (π : κ → ℝ) (hπ : IsDist π) (ψ : κ → X → ℂ) (hψ : ∀ k, IsUnitVec (ψ k))
    (E : κ → Matrix X X ℂ) (hE : ∀ k, IsEffect (E k)) (ν : ℝ)
    (h71 : ∑ k, π k * (E k * proj (ψ k)).trace.re ≥ 1 - ν)
    (J : κ × κ → ℝ) (hJ : IsDist J) (hJK : ∀ k, ∑ k', J (k, k') = π k) (ε δ : ℝ)
    (hfail : ∑ k, ∑ k', J (k, k') * (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤ δ)
    (htv : tv (fun k' => ∑ k, J (k, k')) π ≤ δ) :
    ∑ k, ∑ k', J (k, k') * (E k' * proj (ψ k)).trace.re ≥ 1 - ν - 2 * δ - Real.sqrt ε := by
  have htr : ∀ (M : Matrix X X ℂ) (u : X → ℂ), (M * proj u).trace = star u ⬝ᵥ (M *ᵥ u) := by
    intro M u
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  set f : κ → κ → ℝ := fun k k' => (E k' * proj (ψ k)).trace.re with hfdef
  set g : κ → ℝ := fun k' => f k' k' with hgdef
  have hf0 : ∀ k k', 0 ≤ f k k' := by
    intro k k'
    simp only [hfdef, htr]
    exact psd_re_nonneg (E k') (hE k').1 (ψ k)
  have hunit : ∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1 := hψ
  have hg1 : ∀ k', g k' ≤ 1 := by
    intro k'
    simp only [hgdef, hfdef, htr]
    calc (star (ψ k') ⬝ᵥ (E k' *ᵥ ψ k')).re ≤ (star (ψ k') ⬝ᵥ ψ k').re := effect_le _ (hE k') _
      _ = 1 := by rw [re_self, hunit]
  have hpt : ∀ k k', g k' - Real.sqrt ε -
      (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤ f k k' := by
    intro k k'
    split_ifs with hc
    · have := hg1 k'
      have := hf0 k k'
      have := Real.sqrt_nonneg ε
      linarith
    · push Not at hc
      have hb := pure_bound (E k') (hE k') (ψ k) (ψ k') (hunit k) (hunit k')
      have hinner : inner (ψ k') (ψ k) = star (ψ k') ⬝ᵥ ψ k := rfl
      rw [hinner] at hc
      have hs : Real.sqrt (1 - ‖star (ψ k') ⬝ᵥ ψ k‖ ^ 2) ≤ Real.sqrt ε :=
        Real.sqrt_le_sqrt (by linarith)
      simp only [hgdef, hfdef, htr]
      linarith
  have hJ1 : ∑ k, ∑ k', J (k, k') = 1 := by
    rw [← Fintype.sum_prod_type (f := J)]
    exact hJ.2
  -- step 2: compare with the diagonal
  have step2 : ∑ k, ∑ k', J (k, k') * g k' - Real.sqrt ε - δ ≤ ∑ k, ∑ k', J (k, k') * f k k' := by
    have h1 : ∑ k, ∑ k', J (k, k') * (g k' - Real.sqrt ε -
        (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)) ≤ ∑ k, ∑ k', J (k, k') * f k k' :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
        mul_le_mul_of_nonneg_left (hpt k k') (hJ.1 _)
    have h2 : ∑ k, ∑ k', J (k, k') * (g k' - Real.sqrt ε -
        (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)) =
        ∑ k, ∑ k', J (k, k') * g k' - Real.sqrt ε * ∑ k, ∑ k', J (k, k') -
          ∑ k, ∑ k', J (k, k') * (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    rw [h2, hJ1] at h1
    linarith
  -- step 3: the second marginal
  set J2 : κ → ℝ := fun k' => ∑ k, J (k, k') with hJ2
  have hsw : ∑ k, ∑ k', J (k, k') * g k' = ∑ k', J2 k' * g k' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [hJ2, Finset.sum_mul]
  have hJ2sum : ∑ k', J2 k' = 1 := by
    rw [hJ2]
    simp only
    rw [Finset.sum_comm]
    exact hJ1
  have hpt3 : ∀ k', (J2 k' - π k') * g k' ≥ ((J2 k' - π k') - |J2 k' - π k'|) / 2 := by
    intro k'
    have hg0 : 0 ≤ g k' := hf0 k' k'
    have hg1' := hg1 k'
    rcases le_or_gt 0 (J2 k' - π k') with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_neg h]
      nlinarith
  have step3 : ∑ k', J2 k' * g k' ≥ ∑ k', π k' * g k' - tv J2 π := by
    have h1 : ∑ k', (J2 k' - π k') * g k' ≥ ∑ k', ((J2 k' - π k') - |J2 k' - π k'|) / 2 :=
      Finset.sum_le_sum fun k' _ => hpt3 k'
    have h2 : ∑ k', ((J2 k' - π k') - |J2 k' - π k'|) / 2 = - tv J2 π := by
      unfold tv
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hJ2sum, hπ.2]
      ring
    have h3 : ∑ k', (J2 k' - π k') * g k' = ∑ k', J2 k' * g k' - ∑ k', π k' * g k' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      ring
    rw [h3, h2] at h1
    linarith
  have h71' : ∑ k', π k' * g k' ≥ 1 - ν := h71
  have htv' : tv J2 π ≤ δ := htv
  show 1 - ν - 2 * δ - Real.sqrt ε ≤ ∑ k, ∑ k', J (k, k') * f k k'
  rw [hsw] at step2
  linarith
