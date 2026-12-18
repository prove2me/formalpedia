-- Prove2me | solution 1 for QVolKLS.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:43:01.13046+00:00
-- url     : https://prove2.me/submissions/0bb74a4e-2ba0-434d-9820-da1fde84a117

import Definitions.hex_85.hex_5b.Def_QVolKLS_fourthMomentNorm

set_option autoImplicit false

open QVolKLS
open QAlgorithms
open scoped ComplexOrder Matrix MatrixOrder

namespace L35Aux

lemma trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [hSh] at this
  exact this.trace_nonneg

/-- `‖P₁ − P₂‖₁ ≤ tr P₁ + tr P₂` for positive semidefinite `P₁, P₂`. -/
lemma traceNorm_psd_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P1 P2 : Matrix ι ι ℂ}
    (h1 : P1.PosSemidef) (h2 : P2.PosSemidef) :
    traceNorm (P1 - P2) ≤ P1.trace.re + P2.trace.re := by
  set X := P1 - P2 with hXdef
  have hX : X.IsHermitian := h1.1.sub h2.1
  have hsa : IsSelfAdjoint X := hX
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := fun f =>
    (Matrix.finite_real_spectrum (A := X)).continuousOn f
  set sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1 with hsgn
  set S := cfc sgn X with hS
  have hnorm : traceNorm X = (X * S).trace.re := by
    unfold traceNorm
    have hXX : Xᴴ * X = X ^ 2 := by rw [hX.eq, sq]
    rw [hXX, ← cfc_pow_id (R := ℝ) X 2, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X]
    have hXS : X * S = cfc (fun x : ℝ => x * sgn x) X := by
      rw [hS, cfc_mul (fun x : ℝ => x) sgn X (hcont _) (hcont _), cfc_id' ℝ X]
    rw [hXS]
    congr 2
    refine cfc_congr fun x _ => ?_
    simp only [Function.comp, hsgn]
    rw [Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have h1S : (1 - S).PosSemidef := by
    have e : 1 - S = cfc (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x - sgn x) X := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) sgn X (hcont _) (hcont _), cfc_const_one ℝ X]
    rw [e]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => ?_)
    simp only [hsgn]
    split_ifs <;> norm_num
  have h1S' : (1 + S).PosSemidef := by
    have e : 1 + S = cfc (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x + sgn x) X := by
      rw [cfc_add (a := X) (f := fun _ : ℝ => (1 : ℝ)) (g := sgn) (hf := hcont _) (hg := hcont _),
        cfc_const_one ℝ X]
    rw [e]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => ?_)
    simp only [hsgn]
    split_ifs <;> norm_num
  rw [hnorm, hXdef, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have a1 := trace_mul_nonneg h1 h1S
  have a2 := trace_mul_nonneg h2 h1S'
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at a1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add] at a2
  have b1 := (Complex.nonneg_iff.mp a1).1
  have b2 := (Complex.nonneg_iff.mp a2).1
  simp only [Complex.sub_re, Complex.add_re] at b1 b2
  linarith

/-- The squared norm as a Hermitian form. -/
lemma normSq_eq {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    (((∑ q, ‖v q‖ ^ 2 : ℝ)) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Unitaries preserve the Euclidean norm. -/
lemma normSq_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (v : κ → ℂ) :
    ∑ q, ‖∑ q', U q q' * v q'‖ ^ 2 = ∑ q, ‖v q‖ ^ 2 := by
  have h : ∀ q, (∑ q', U q q' * v q') = (U *ᵥ v) q := fun q => rfl
  simp only [h]
  apply Complex.ofReal_injective
  rw [normSq_eq, normSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hUU, Matrix.one_mulVec]

/-- The partial trace over the middle register is positive semidefinite. -/
lemma traceOutMid_psd {β ε σ : Type*} [Fintype β] [Fintype ε] [Fintype σ]
    (v : β × ε × σ → ℂ) : (traceOutMid v).PosSemidef := by
  have e : traceOutMid v = ∑ x : ε, Matrix.vecMulVec (fun P : β × σ => v (P.1, x, P.2))
      (star fun P : β × σ => v (P.1, x, P.2)) := by
    ext P Q
    simp [traceOutMid, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_vecMulVec_self_star _

lemma traceOutMid_trace {β ε σ : Type*} [Fintype β] [Fintype ε] [Fintype σ]
    (v : β × ε × σ → ℂ) : (traceOutMid v).trace.re = ∑ q, ‖v q‖ ^ 2 := by
  have h : (traceOutMid v).trace = (((∑ q, ‖v q‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, traceOutMid, Matrix.of_apply, Complex.ofReal_sum]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

end L35Aux

open L35Aux in
theorem solution {β ε σ : Type*} [Fintype β] [DecidableEq β] [Fintype ε] [DecidableEq ε]
    [Fintype σ] [DecidableEq σ] (e0 : ε) (R : Matrix σ σ ℂ)
    (hR : R ∈ Matrix.unitaryGroup σ ℂ) (Rt : β → Matrix (ε × σ) (ε × σ) ℂ)
    (hRt : ∀ z, Rt z ∈ Matrix.unitaryGroup (ε × σ) ℂ) (Ψ : σ → ℂ) (hΨ : jointNorm Ψ = 1)
    (p : β → ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (G : Finset β) (ξ ι : ℝ)
    (hξ : 0 ≤ ξ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hbad : ∑ z ∈ Gᶜ, p z ≤ ι)
    (hgood : ∀ z ∈ G,
      jointNorm (fun q : ε × σ =>
        (∑ q' : ε × σ, Rt z q q' * (if q'.1 = e0 then Ψ q'.2 else 0)) -
          (if q.1 = e0 then ∑ x', R q.2 x' * Ψ x' else 0)) ≤ ξ) :
    jointNorm (fun q : β × ε × σ =>
        (∑ q' : ε × σ, Rt q.1 q.2 q' *
            (((Real.sqrt (p q.1) : ℝ) : ℂ) * (if q'.1 = e0 then Ψ q'.2 else 0))) -
          ((Real.sqrt (p q.1) : ℝ) : ℂ) * (if q.2.1 = e0 then ∑ x', R q.2.2 x' * Ψ x' else 0))
      ≤ ξ + 2 * Real.sqrt ι ∧
    traceDist
        (traceOutMid (fun q : β × ε × σ => ∑ q' : ε × σ, Rt q.1 q.2 q' *
            (((Real.sqrt (p q.1) : ℝ) : ℂ) * (if q'.1 = e0 then Ψ q'.2 else 0))))
        (traceOutMid (fun q : β × ε × σ =>
            ((Real.sqrt (p q.1) : ℝ) : ℂ) * (if q.2.1 = e0 then ∑ x', R q.2.2 x' * Ψ x' else 0)))
      ≤ ξ + 2 * Real.sqrt ι := by
  classical
  -- notation
  set Ψ0 : ε × σ → ℂ := fun q' => if q'.1 = e0 then Ψ q'.2 else 0 with hΨ0
  set RΨ : ε × σ → ℂ := fun q => if q.1 = e0 then ∑ x', R q.2 x' * Ψ x' else 0 with hRΨ
  set u : β → ε × σ → ℂ := fun z q => ∑ q', Rt z q q' * Ψ0 q' with hu
  set a : β × ε × σ → ℂ := fun q => ∑ q' : ε × σ, Rt q.1 q.2 q' *
    (((Real.sqrt (p q.1) : ℝ) : ℂ) * Ψ0 q') with ha
  set b : β × ε × σ → ℂ := fun q => ((Real.sqrt (p q.1) : ℝ) : ℂ) * RΨ q.2 with hb
  set δ : ℝ := ξ + 2 * Real.sqrt ι with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- norms
  have hΨn : ∑ x, ‖Ψ x‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ x, ‖Ψ x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    unfold jointNorm at hΨ
    rw [Real.sqrt_eq_one] at hΨ
    exact hΨ
  have hext : ∀ f : σ → ℂ, ∑ q : ε × σ, ‖(if q.1 = e0 then f q.2 else 0)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    intro f
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e0]
    · simp
    · intro e _ he
      simp [he]
    · intro h; exact absurd (Finset.mem_univ e0) h
  have hΨ0n : ∑ q, ‖Ψ0 q‖ ^ 2 = 1 := by rw [hΨ0, hext Ψ, hΨn]
  have hRΨn : ∑ q, ‖RΨ q‖ ^ 2 = 1 := by
    rw [hRΨ, hext (fun s => ∑ x', R s x' * Ψ x'), normSq_unitary R hR Ψ, hΨn]
  have hun : ∀ z, ∑ q, ‖u z q‖ ^ 2 = 1 := by
    intro z
    rw [hu]
    simp only
    rw [normSq_unitary (Rt z) (hRt z) Ψ0, hΨ0n]
  have hau : ∀ z q, a (z, q) = ((Real.sqrt (p z) : ℝ) : ℂ) * u z q := by
    intro z q
    simp only [ha, hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    ring
  -- weighted sums
  have hweight : ∀ f : β → ε × σ → ℂ,
      ∑ q : β × ε × σ, ‖((Real.sqrt (p q.1) : ℝ) : ℂ) * f q.1 q.2‖ ^ 2 =
        ∑ z, p z * ∑ q, ‖f z q‖ ^ 2 := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hp z)]
  have hsq2 : ∀ x y : ℂ, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h := norm_sub_le x y
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  have hsq2' : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h := norm_add_le x y
    nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  -- the error vector
  have hD : ∀ q : β × ε × σ, a q - b q = ((Real.sqrt (p q.1) : ℝ) : ℂ) * (u q.1 q.2 - RΨ q.2) := by
    intro q
    obtain ⟨z, q⟩ := q
    rw [hau]
    simp only [hb]
    ring
  have hN : ∑ q, ‖a q - b q‖ ^ 2 ≤ ξ ^ 2 + 4 * ι := by
    simp only [hD]
    rw [hweight (fun z q => u z q - RΨ q)]
    have hdz4 : ∀ z, ∑ q, ‖u z q - RΨ q‖ ^ 2 ≤ 4 := by
      intro z
      calc ∑ q, ‖u z q - RΨ q‖ ^ 2 ≤ ∑ q, (2 * ‖u z q‖ ^ 2 + 2 * ‖RΨ q‖ ^ 2) :=
            Finset.sum_le_sum fun q _ => hsq2 _ _
        _ = 2 * ∑ q, ‖u z q‖ ^ 2 + 2 * ∑ q, ‖RΨ q‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = 4 := by rw [hun z, hRΨn]; norm_num
    have hdzG : ∀ z ∈ G, ∑ q, ‖u z q - RΨ q‖ ^ 2 ≤ ξ ^ 2 := by
      intro z hz
      have := hgood z hz
      unfold jointNorm at this
      exact (Real.sqrt_le_left hξ).mp this
    rw [← Finset.sum_add_sum_compl G]
    have hG1 : ∑ z ∈ G, p z ≤ 1 := by
      rw [← hp1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hp z
    have e1 : ∑ z ∈ G, p z * ∑ q, ‖u z q - RΨ q‖ ^ 2 ≤ ∑ z ∈ G, p z * ξ ^ 2 :=
      Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hdzG z hz) (hp z)
    have e2 : ∑ z ∈ Gᶜ, p z * ∑ q, ‖u z q - RΨ q‖ ^ 2 ≤ ∑ z ∈ Gᶜ, p z * 4 :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hdz4 z) (hp z)
    rw [← Finset.sum_mul] at e1 e2
    nlinarith [sq_nonneg ξ]
  have hpart1 : jointNorm (fun q => a q - b q) ≤ δ := by
    unfold jointNorm
    calc Real.sqrt (∑ q, ‖a q - b q‖ ^ 2) ≤ Real.sqrt (ξ ^ 2 + 4 * ι) := Real.sqrt_le_sqrt hN
      _ ≤ δ := by
        rw [Real.sqrt_le_left hδ0, hδ]
        have := Real.sq_sqrt hι0
        nlinarith [Real.sqrt_nonneg ι, mul_nonneg hξ (Real.sqrt_nonneg ι)]
  refine ⟨hpart1, ?_⟩
  -- part 2
  have hNδ : ∑ q, ‖a q - b q‖ ^ 2 ≤ δ ^ 2 := by
    have h0 : 0 ≤ ∑ q, ‖a q - b q‖ ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
    have := hpart1
    unfold jointNorm at this
    exact (Real.sqrt_le_left hδ0).mp this
  have han : ∑ q, ‖a q‖ ^ 2 = 1 := by
    have : ∀ q : β × ε × σ, a q = ((Real.sqrt (p q.1) : ℝ) : ℂ) * u q.1 q.2 := fun q => hau q.1 q.2
    simp only [this]
    rw [hweight u]
    simp [hun, hp1]
  have hbn : ∑ q, ‖b q‖ ^ 2 = 1 := by
    simp only [hb]
    rw [hweight (fun _ q => RΨ q)]
    simp [hRΨn, hp1]
  have hab : ∑ q, ‖a q + b q‖ ^ 2 ≤ 4 := by
    calc ∑ q, ‖a q + b q‖ ^ 2 ≤ ∑ q, (2 * ‖a q‖ ^ 2 + 2 * ‖b q‖ ^ 2) :=
          Finset.sum_le_sum fun q _ => hsq2' _ _
      _ = 2 * ∑ q, ‖a q‖ ^ 2 + 2 * ∑ q, ‖b q‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 := by rw [han, hbn]; norm_num
  -- the polarization bound
  have hbound : ∀ t : ℝ, 0 < t →
      traceDist (traceOutMid a) (traceOutMid b) ≤ t ^ 2 + (∑ q, ‖a q - b q‖ ^ 2) / (4 * t ^ 2) := by
    intro t ht
    set x' : β × ε × σ → ℂ := fun q => ((t / 2 : ℝ) : ℂ) * (a q + b q) +
      ((1 / (2 * t) : ℝ) : ℂ) * (a q - b q) with hx'
    set y' : β × ε × σ → ℂ := fun q => ((t / 2 : ℝ) : ℂ) * (a q + b q) -
      ((1 / (2 * t) : ℝ) : ℂ) * (a q - b q) with hy'
    have hpol : traceOutMid a - traceOutMid b = traceOutMid x' - traceOutMid y' := by
      ext P Q
      simp only [traceOutMid, Matrix.sub_apply, Matrix.of_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hx', hy', map_add, map_sub, map_mul, Complex.conj_ofReal]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      ring
    have hle := traceNorm_psd_sub_le (traceOutMid_psd x') (traceOutMid_psd y')
    rw [traceOutMid_trace, traceOutMid_trace] at hle
    have hpar : ∑ q, ‖x' q‖ ^ 2 + ∑ q, ‖y' q‖ ^ 2 =
        2 * ((t / 2) ^ 2 * ∑ q, ‖a q + b q‖ ^ 2) +
          2 * ((1 / (2 * t)) ^ 2 * ∑ q, ‖a q - b q‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hx', hy']
      set A : ℂ := ((t / 2 : ℝ) : ℂ) * (a q + b q)
      set B : ℂ := ((1 / (2 * t) : ℝ) : ℂ) * (a q - b q)
      have hA : ‖A‖ ^ 2 = (t / 2) ^ 2 * ‖a q + b q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hB : ‖B‖ ^ 2 = (1 / (2 * t)) ^ 2 * ‖a q - b q‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hp' : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_add, Complex.normSq_sub]
        ring
      rw [hp', hA, hB]
    unfold traceDist
    rw [hpol]
    have h4 : (t / 2) ^ 2 * ∑ q, ‖a q + b q‖ ^ 2 ≤ (t / 2) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have e3 : (1 / (2 * t)) ^ 2 * ∑ q, ‖a q - b q‖ ^ 2 =
        (∑ q, ‖a q - b q‖ ^ 2) / (4 * t ^ 2) := by
      field_simp
      ring
    have : traceNorm (traceOutMid x' - traceOutMid y') ≤
        2 * ((t / 2) ^ 2 * 4) + 2 * ((∑ q, ‖a q - b q‖ ^ 2) / (4 * t ^ 2)) := by
      rw [← e3]; linarith
    linarith
  -- optimize over `t`
  change traceDist (traceOutMid a) (traceOutMid b) ≤ δ
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδη : 0 < δ + η := by linarith
  set t := Real.sqrt ((δ + η) / 2) with ht
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = (δ + η) / 2 := Real.sq_sqrt (by linarith)
  have hb := hbound t htpos
  rw [ht2] at hb
  have hfrac : (∑ q, ‖a q - b q‖ ^ 2) / (4 * ((δ + η) / 2)) ≤ (δ + η) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hNδ, hδ0, hη]
  linarith
