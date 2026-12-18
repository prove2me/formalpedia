-- Prove2me | solution 1 for IntersubjGPT.qubit_four_outcome_example
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:16.137437+00:00
-- url     : https://prove2.me/submissions/438498b0-d498-4c16-bb44-9c8cc10c4f23

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma q4_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma q4_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply q4_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith

/-- In finite dimension, `0 ≤ b ≤ a` implies `range b ⊆ range a`. -/
private lemma q4_range_le [FiniteDimensional ℂ H] {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.range (b : H →ₗ[ℂ] H) ≤ LinearMap.range (a : H →ₗ[ℂ] H) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsa := ((ContinuousLinearMap.nonneg_iff_isPositive a).mp ha).isSymmetric
  have hsb := ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).isSymmetric
  exact (ContinuousLinearMap.ker_le_ker_iff_range_le_range hsb hsa).mp (q4_ker_le hb hba)

/-- A POVM whose distinct elements have trivially intersecting ranges is intersubjective
(finite dimension). -/
private lemma q4_isIS [FiniteDimensional ℂ H] {X : Type*} [Fintype X] (A : X → H →L[ℂ] H)
    (hA : IsPOVM A)
    (hr : ∀ x x', x ≠ x' →
      LinearMap.range (A x : H →ₗ[ℂ] H) ⊓ LinearMap.range (A x' : H →ₗ[ℂ] H) = ⊥) :
    IsIntersubjective (qEffects H) 1 A := by
  classical
  intro B hB
  obtain ⟨⟨hBeff, _⟩, hB1, hB2⟩ := hB
  have hoff : ∀ x x', x ≠ x' → B (x, x') = 0 := by
    intro x x' hxx'
    have hb0 : 0 ≤ B (x, x') := (hBeff (x, x')).1
    have hle1 : B (x, x') ≤ A x := by
      rw [← hB1 x]
      exact Finset.single_le_sum (f := fun y => B (x, y)) (fun i _ => (hBeff (x, i)).1)
        (Finset.mem_univ x')
    have hle2 : B (x, x') ≤ A x' := by
      rw [← hB2 x']
      exact Finset.single_le_sum (f := fun y => B (y, x')) (fun i _ => (hBeff (i, x')).1)
        (Finset.mem_univ x)
    have hbot : LinearMap.range (B (x, x') : H →ₗ[ℂ] H) = ⊥ := by
      rw [eq_bot_iff, ← hr x x' hxx']
      exact le_inf (q4_range_le hb0 hle1) (q4_range_le hb0 hle2)
    ext v
    have hv : (B (x, x') : H →ₗ[ℂ] H) v ∈ LinearMap.range (B (x, x') : H →ₗ[ℂ] H) :=
      LinearMap.mem_range_self _ v
    rw [hbot, Submodule.mem_bot] at hv
    simpa using hv
  have hdiag : ∑ x, B (x, x) = ∑ x, A x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hB1 x, Finset.sum_eq_single x (fun y _ hy => hoff x y (Ne.symm hy))
      (fun h => absurd (Finset.mem_univ x) h)]
  rw [hdiag, hA.2, one_smul]

end General

section Qubit

private lemma q4_ket0_0 : ket0 0 = 1 := by simp [ket0]
private lemma q4_ket0_1 : ket0 1 = 0 := by simp [ket0]
private lemma q4_ket1_0 : ket1 0 = 0 := by simp [ket1]
private lemma q4_ket1_1 : ket1 1 = 1 := by simp [ket1]
private lemma q4_ketPlus_0 : ketPlus 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketPlus, ket0, ket1]
private lemma q4_ketPlus_1 : ketPlus 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketPlus, ket0, ket1]
private lemma q4_ketMinus_0 : ketMinus 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketMinus, ket0, ket1]
private lemma q4_ketMinus_1 : ketMinus 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ketMinus, ket0, ket1]

private lemma q4_s_mul_s :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [this]; push_cast; ring

private lemma q4_t_mul_t : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← mul_inv, h]; norm_num

private lemma q4_s_ne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := q4_s_mul_s
  rw [h, zero_mul] at this
  norm_num at this

private lemma q4_inner (v z : Qubit) :
    ⟪v, z⟫_ℂ = (starRingEnd ℂ) (v 0) * z 0 + (starRingEnd ℂ) (v 1) * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Two non-proportional qubit vectors span lines meeting only in `0`. -/
private lemma q4_span_inf_eq_bot (v u : Qubit) (hdet : v 0 * u 1 - v 1 * u 0 ≠ 0) :
    (ℂ ∙ v) ⊓ (ℂ ∙ u) = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hw1, hw2⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw2
  have h0 := congrArg (fun w : Qubit => w 0) hb
  have h1 := congrArg (fun w : Qubit => w 1) hb
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  have : a * (v 0 * u 1 - v 1 * u 0) = 0 := by linear_combination (-(u 1)) * h0 + u 0 * h1
  rcases mul_eq_zero.mp this with ha | ha
  · rw [Submodule.mem_bot, ha, zero_smul]
  · exact absurd ha hdet

private lemma q4_range_ketBra_le (k : ℂ) (v : Qubit) :
    LinearMap.range ((k • ketBra v : Qubit →L[ℂ] Qubit) : Qubit →ₗ[ℂ] Qubit) ≤ ℂ ∙ v := by
  rintro w ⟨z, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨k * ⟪v, z⟫_ℂ, ?_⟩
  simp [ketBra, InnerProductSpace.rankOne_apply, smul_smul]

private lemma q4_nonneg (v : Qubit) : 0 ≤ ((1 / 2 : ℝ) : ℂ) • ketBra v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self v).smul_of_nonneg
    (Complex.zero_le_real.mpr (by norm_num))

end Qubit

theorem solution :
    let A : Fin 4 → Qubit →L[ℂ] Qubit :=
      ![((1 / 2 : ℝ) : ℂ) • ketBra ket0, ((1 / 2 : ℝ) : ℂ) • ketBra ket1,
        ((1 / 2 : ℝ) : ℂ) • ketBra ketPlus, ((1 / 2 : ℝ) : ℂ) • ketBra ketMinus]
    IsPOVM A ∧
      (∀ x x', x ≠ x' →
        LinearMap.range (A x : Qubit →ₗ[ℂ] Qubit) ⊓ LinearMap.range (A x' : Qubit →ₗ[ℂ] Qubit) = ⊥) ∧
      IsIntersubjective (qEffects Qubit) 1 A ∧ ¬ IsPVM A := by
  intro A
  let vec : Fin 4 → Qubit := ![ket0, ket1, ketPlus, ketMinus]
  have hAv : ∀ x, A x = ((1 / 2 : ℝ) : ℂ) • ketBra (vec x) := by
    intro x; fin_cases x <;> rfl
  have hpos : ∀ x, 0 ≤ A x := fun x => by rw [hAv]; exact q4_nonneg _
  have hsum : ∑ x, A x = 1 := by
    rw [Fin.sum_univ_four]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    fin_cases i
    · simp [A, ketBra, InnerProductSpace.rankOne_apply, q4_inner, q4_ket0_0, q4_ket0_1,
        q4_ket1_0, q4_ket1_1, q4_ketPlus_0, q4_ketPlus_1, q4_ketMinus_0, q4_ketMinus_1]
      linear_combination (z.ofLp 0) * q4_t_mul_t
    · simp [A, ketBra, InnerProductSpace.rankOne_apply, q4_inner, q4_ket0_0, q4_ket0_1,
        q4_ket1_0, q4_ket1_1, q4_ketPlus_0, q4_ketPlus_1, q4_ketMinus_0, q4_ketMinus_1]
      linear_combination (z.ofLp 1) * q4_t_mul_t
  have hPOVM : IsPOVM A := by
    refine ⟨fun x => ⟨hpos x, ?_⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (f := A) (fun i _ => hpos i) (Finset.mem_univ x)
  have hdet : ∀ x x', x ≠ x' → vec x 0 * vec x' 1 - vec x 1 * vec x' 0 ≠ 0 := by
    have hs := q4_s_ne
    have hss := q4_s_mul_s
    intro x x' hxx'
    fin_cases x <;> fin_cases x' <;>
      simp [vec, q4_ket0_0, q4_ket0_1, q4_ket1_0, q4_ket1_1, q4_ketPlus_0, q4_ketPlus_1,
        q4_ketMinus_0, q4_ketMinus_1] at hxx' ⊢
    all_goals first
      | exact hs
      | (intro h; rw [q4_t_mul_t] at h; norm_num at h)
  have hr : ∀ x x', x ≠ x' →
      LinearMap.range (A x : Qubit →ₗ[ℂ] Qubit) ⊓ LinearMap.range (A x' : Qubit →ₗ[ℂ] Qubit) = ⊥ := by
    intro x x' hxx'
    rw [eq_bot_iff, ← q4_span_inf_eq_bot (vec x) (vec x') (hdet x x' hxx'), hAv, hAv]
    exact inf_le_inf (q4_range_ketBra_le _ _) (q4_range_ketBra_le _ _)
  refine ⟨hPOVM, hr, q4_isIS A hPOVM hr, ?_⟩
  -- `½|0⟩⟨0|` is not idempotent
  intro hPVM
  have hidem : A 0 * A 0 = A 0 := (hPVM.2 0).isIdempotentElem
  have h := congrArg (fun T : Qubit →L[ℂ] Qubit => (T ket0) 0) hidem
  have hn : ‖ket0‖ = 1 := by simp [ket0]
  simp [A, ketBra, InnerProductSpace.rankOne_apply, hn] at h
  rw [q4_ket0_0] at h
  norm_num at h
