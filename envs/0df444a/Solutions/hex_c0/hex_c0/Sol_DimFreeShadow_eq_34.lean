-- Prove2me | solution 1 for DimFreeShadow.eq_34
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:05.071982+00:00
-- url     : https://prove2.me/submissions/ace2f3d5-1e59-4fcc-af29-4aaebbeaa7c1

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_8f.hex_6e.Def_DimFreeShadow_thresholdObs

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open DimFreeShadow Matrix
open ShadowTomography.UpperBound (tensorPow)
open scoped MatrixOrder ComplexOrder

namespace DS34

variable {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}

theorem tensorProd_mul (A B : Fin k → Matrix d d ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun i => A i * B i) := by
  ext x z
  simp only [tensorProd, mul_apply, of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tensorProd_conjTranspose (A : Fin k → Matrix d d ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensorProd, conjTranspose_apply, star_prod]

theorem tensorProd_posSemidef (A : Fin k → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tensorProd A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tensorProd A = (tensorProd B)ᴴ * tensorProd B := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem sum_tensorProd_eq_one (E : Matrix d d ℂ) :
    ∑ v : Fin k → Bool, tensorProd (fun i => if v i then E else 1 - E) = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensorProd, of_apply]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then E else 1 - E) (x i) (y i))]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  have : ∀ i, E (x i) (y i) + (1 - E) (x i) (y i) = (1 : Matrix d d ℂ) (x i) (y i) := by
    intro i; simp [Matrix.sub_apply]
  simp_rw [this, one_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h i (Finset.mem_univ i)
  · intro h i _; rw [h]

theorem posSemidef_finset_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin k → d) (Fin k → d) ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))


theorem trace_tensorPow_mul_tensorProd (ρ : Matrix d d ℂ) (A : Fin k → Matrix d d ℂ) :
    (tensorPow ρ k * tensorProd A).trace = ∏ i, (ρ * A i).trace := by
  simp only [Matrix.trace, mul_apply, diag_apply, tensorPow, tensorProd, of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  have h1 : ∀ x : Fin k → d, ∑ y : Fin k → d, ∏ i, ρ (x i) (y i) * A i (y i) (x i) =
      ∏ i, ∑ b, ρ (x i) b * A i b (x i) := fun x =>
    (Fintype.prod_sum (fun i (b : d) => ρ (x i) b * A i b (x i))).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i (a : d) => ∑ b, ρ a b * A i b a)).symm

theorem trace_mul_im_eq_zero (E ρ : Matrix d d ℂ) (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    (E * ρ).trace.im = 0 := by
  have h : star (E * ρ).trace = (E * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hE.eq, hρ.eq, Matrix.trace_mul_comm]
  have := Complex.conj_eq_iff_im.mp h
  exact this

theorem trace_mul_re_nonneg (E ρ : Matrix d d ℂ) (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hB' : ρ = Bᴴ * B := hB
  have : (E * ρ).trace = (B * E * Bᴴ).trace := by
    rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  have hpsd : (B * E * Bᴴ).PosSemidef := hE.mul_mul_conjTranspose_same B
  have := hpsd.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

/-- The weight `θ` (`v_i = 1`) or `1 − θ` (`v_i = 0`). -/
theorem trace_rho_factor (E ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (b : Bool) :
    (ρ * (if b then E else 1 - E)).trace = if b then (E * ρ).trace else 1 - (E * ρ).trace := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.2, Matrix.trace_mul_comm]
  · simp only [if_true]
    rw [Matrix.trace_mul_comm]

/-- Clause 1: `F` is an effect. -/
theorem thresholdObs_isEffect (E : Matrix d d ℂ) (hE : QAlgorithms.IsEffect E) (c : ℝ) :
    QAlgorithms.IsEffect (thresholdObs E k c) := by
  classical
  have hT : ∀ v : Fin k → Bool, (tensorProd (fun i => if v i then E else 1 - E)).PosSemidef :=
    fun v => tensorProd_posSemidef _ (fun i => by split_ifs; exacts [hE.1, hE.2])
  set S := Finset.univ.filter
    (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)) with hS
  have hF : thresholdObs E k c = ∑ v ∈ S, tensorProd (fun i => if v i then E else 1 - E) := by
    unfold thresholdObs
    rw [hS]
  refine ⟨?_, ?_⟩
  · rw [hF]
    exact posSemidef_finset_sum _ _ (fun v _ => hT v)
  · have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0))
      (fun v => tensorProd (fun i => if v i then E else 1 - E))
    rw [sum_tensorProd_eq_one] at hsplit
    have : 1 - thresholdObs E k c = ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => ¬ c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
        tensorProd (fun i => if v i then E else 1 - E) := by
      rw [hF, ← hsplit, hS, add_sub_cancel_left]
    rw [this]
    exact posSemidef_finset_sum _ _ (fun v _ => hT v)


/-- Clause 2: `Tr(ρ^{⊗k} F)` is the binomial tail. -/
theorem thresholdObs_trace (E : Matrix d d ℂ) (hE : QAlgorithms.IsEffect E) (c : ℝ)
    (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (tensorPow ρ k * thresholdObs E k c).trace.re =
      ∑ v ∈ Finset.univ.filter
          (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
        ∏ i, (if v i then (E * ρ).trace.re else 1 - (E * ρ).trace.re) := by
  classical
  have ht : (E * ρ).trace = (((E * ρ).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [trace_mul_im_eq_zero E ρ hE.1.isHermitian hρ.1.isHermitian])
  unfold thresholdObs
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [trace_tensorPow_mul_tensorProd]
  simp_rw [trace_rho_factor E ρ hρ]
  rw [ht]
  have : (∏ i, (if v i then (((E * ρ).trace.re : ℝ) : ℂ) else 1 - (((E * ρ).trace.re : ℝ) : ℂ))) =
      (((∏ i, (if v i then (E * ρ).trace.re else 1 - (E * ρ).trace.re)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  rw [this, Complex.ofReal_re]
  simp only [Complex.ofReal_re]


section Tail
open MeasureTheory ProbabilityTheory


/-- Hoeffding's lemma for a Bernoulli variable. -/
theorem bernoulli_hoeffding (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) (ht : 0 < t) :
    θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ)) ≤ Real.exp (t ^ 2 / 8) := by
  let μ : Measure Bool := ENNReal.ofReal (1 - θ) • Measure.dirac false +
    ENNReal.ofReal θ • Measure.dirac true
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0]
    simp
  let X : Bool → ℝ := fun b => (if b then 1 else 0) - θ
  have hm : AEMeasurable X μ := (measurable_of_countable X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-θ) (1 - θ) := by
    refine ae_of_all _ (fun ω => ?_)
    cases ω <;> simp [X] <;> constructor <;> linarith
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 - θ) * f false + θ * f true := by
    intro f
    have hi1 : Integrable f (ENNReal.ofReal (1 - θ) • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable f (ENNReal.ofReal θ • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - θ), ENNReal.toReal_ofReal h0]
  have hc : ∫ ω, X ω ∂μ = 0 := by
    rw [hint]; simp [X]; ring
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm hb hc ht
  have hmgf : mgf X μ t = θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ)) := by
    unfold mgf
    rw [hint]
    simp [X]
    ring_nf
  rw [hmgf] at key
  have hnorm : ((‖(1 - θ) - -θ‖₊ : NNReal) : ℝ) = 1 := by
    rw [show (1 - θ) - -θ = (1 : ℝ) by ring]
    simp
  rw [hnorm] at key
  calc θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ))
      ≤ Real.exp ((1 / 2) ^ 2 * t ^ 2 / 2) := key
    _ = Real.exp (t ^ 2 / 8) := by congr 1; ring

/-- Chernoff–Hoeffding upper tail for `k` i.i.d. Bernoulli(`θ`) bits. -/
theorem upper_tail (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : θ ≤ c - γ)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) ≤ Real.exp (-2 * k * γ ^ 2) := by
  set l := 4 * γ with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set w : Bool → ℝ := fun b => if b then θ else 1 - θ with hw
  have hw0 : ∀ b, 0 ≤ w b := fun b => by cases b <;> simp [hw] <;> linarith
  set e : Bool → ℝ := fun b => Real.exp (l * ((if b then (1 : ℝ) else 0) - c)) with he
  have hprod_e : ∀ v : Fin k → Bool, ∏ i, e (v i) =
      Real.exp (l * (∑ i, (if v i then (1 : ℝ) else 0) - k * c)) := by
    intro v
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  -- step a
  have ha : ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, w (v i) ≤ ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) := by
    calc _ ≤ ∑ v ∈ Finset.univ.filter
          (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
          ∏ i, (w (v i) * e (v i)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rw [Finset.mem_filter] at hv
          rw [Finset.prod_mul_distrib, hprod_e]
          have hS : (k : ℝ) * c ≤ ∑ i, (if v i then (1 : ℝ) else 0) := by
            have := hv.2
            rw [le_inv_mul_iff₀ hkpos] at this
            linarith
          have h1' : 1 ≤ Real.exp (l * (∑ i, (if v i then (1 : ℝ) else 0) - k * c)) :=
            Real.one_le_exp (mul_nonneg hl0.le (by linarith))
          have hp : 0 ≤ ∏ i, w (v i) := Finset.prod_nonneg (fun i _ => hw0 _)
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => Finset.prod_nonneg (fun i _ =>
            mul_nonneg (hw0 _) (Real.exp_pos _).le))
  -- step b
  have hb : ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) =
      (θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c))) ^ k := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => w b * e b)]
    simp [Fintype.sum_bool, hw, he, add_comm]
  -- step c
  have hc : θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) ≤
      Real.exp (-2 * γ ^ 2) := by
    have hfac : θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) =
        Real.exp (l * (θ - c)) *
          (θ * Real.exp (l * (1 - θ)) + (1 - θ) * Real.exp (-(l * θ))) := by
      have e1 : Real.exp (l * (1 - c)) = Real.exp (l * (θ - c)) * Real.exp (l * (1 - θ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (l * (0 - c)) = Real.exp (l * (θ - c)) * Real.exp (-(l * θ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]; ring
    rw [hfac]
    have hH := bernoulli_hoeffding θ h0 h1 l hl0
    calc Real.exp (l * (θ - c)) * (θ * Real.exp (l * (1 - θ)) + (1 - θ) * Real.exp (-(l * θ)))
        ≤ Real.exp (l * (θ - c)) * Real.exp (l ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
      _ = Real.exp (l * (θ - c) + l ^ 2 / 8) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * γ ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [hl]
          nlinarith
  have hbase0 : 0 ≤ θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) := by
    have := Real.exp_pos (l * (1 - c)); have := Real.exp_pos (l * (0 - c))
    have : 0 ≤ 1 - θ := by linarith
    positivity
  calc _ ≤ ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) := ha
    _ = _ := hb
    _ ≤ (Real.exp (-2 * γ ^ 2)) ^ k := pow_le_pow_left₀ hbase0 hc k
    _ = Real.exp (-2 * k * γ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Lower tail, by the symmetry `v ↦ ¬v`. -/
theorem lower_tail (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : c + γ ≤ θ)
    (k : ℕ) (hk : 1 ≤ k) :
    1 - ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) ≤ Real.exp (-2 * k * γ ^ 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have htot : ∑ v : Fin k → Bool, ∏ i, (if v i then θ else 1 - θ) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => if b then θ else 1 - θ)]
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0))
    (fun v => ∏ i, (if v i then θ else 1 - θ))
  rw [htot] at hsplit
  have h1m : 1 - ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) =
      ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => ¬ c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) := by linarith
  rw [h1m]
  let σ : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun v i => !(v i)
      invFun := fun v i => !(v i)
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp }
  have hmean : ∀ v : Fin k → Bool, (k : ℝ)⁻¹ * ∑ i, (if σ v i then (1 : ℝ) else 0) =
      1 - (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0) := by
    intro v
    have : ∀ i, (if σ v i then (1 : ℝ) else 0) = 1 - (if v i then (1 : ℝ) else 0) := by
      intro i; simp only [σ, Equiv.coe_fn_mk]; by_cases h : v i = true <;> simp [h]
    simp_rw [this]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hw : ∀ v : Fin k → Bool, ∏ i, (if σ v i then 1 - θ else 1 - (1 - θ)) =
      ∏ i, (if v i then θ else 1 - θ) := by
    intro v
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [σ, Equiv.coe_fn_mk]; by_cases h : v i = true <;> simp [h]
  calc ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => ¬ c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ)
      ≤ ∑ v : Fin k → Bool, if 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if σ v i then (1 : ℝ) else 0) then
          ∏ i, (if σ v i then 1 - θ else 1 - (1 - θ)) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum (fun v _ => ?_)
        rw [hmean, hw]
        have hnn : 0 ≤ ∏ i, (if v i then θ else 1 - θ) :=
          Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith)
        by_cases ha : c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)
        · rw [if_neg (not_not.mpr ha)]
          split_ifs
          · exact hnn
          · exact le_rfl
        · rw [if_pos ha, if_pos (by linarith [not_le.mp ha])]
    _ = ∑ u : Fin k → Bool, if 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if u i then (1 : ℝ) else 0) then
          ∏ i, (if u i then 1 - θ else 1 - (1 - θ)) else 0 :=
        Fintype.sum_equiv σ _ _ (fun v => rfl)
    _ = ∑ u ∈ Finset.univ.filter
          (fun u : Fin k → Bool => 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if u i then (1 : ℝ) else 0)),
          ∏ i, (if u i then 1 - θ else 1 - (1 - θ)) := by rw [Finset.sum_filter]
    _ ≤ Real.exp (-2 * k * γ ^ 2) :=
        upper_tail (1 - θ) (1 - c) γ (by linarith) (by linarith) hγ (by linarith) k hk

end Tail


theorem ceil_bound (C ϵ : ℝ) (hϵ : 0 < ϵ) (hC : Real.exp (-C / 8) ≤ 1 / 8) :
    Real.exp (-2 * (⌈C / ϵ ^ 2⌉₊ : ℝ) * (ϵ / 4) ^ 2) ≤ 1 / 8 := by
  have hϵ2 : 0 < ϵ ^ 2 := by positivity
  have hN : C / ϵ ^ 2 ≤ (⌈C / ϵ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hN' : C ≤ (⌈C / ϵ ^ 2⌉₊ : ℝ) * ϵ ^ 2 := by
    rw [div_le_iff₀ hϵ2] at hN; exact hN
  refine le_trans (Real.exp_le_exp.mpr ?_) hC
  nlinarith

end DS34

open DS34 in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (E : Matrix d d ℂ)
    (hE : QAlgorithms.IsEffect E) (k : ℕ) (hk : 1 ≤ k) (c : ℝ) :
    QAlgorithms.IsEffect (thresholdObs E k c) ∧
    (∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ →
      (tensorPow ρ k * thresholdObs E k c).trace.re =
        ∑ v ∈ Finset.univ.filter
            (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
          ∏ i, (if v i then (E * ρ).trace.re else 1 - (E * ρ).trace.re)) ∧
    (∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ → ∀ γ : ℝ, 0 < γ →
      ((E * ρ).trace.re ≤ c - γ →
        (tensorPow ρ k * thresholdObs E k c).trace.re ≤ Real.exp (-2 * k * γ ^ 2)) ∧
      (c + γ ≤ (E * ρ).trace.re →
        1 - (tensorPow ρ k * thresholdObs E k c).trace.re ≤ Real.exp (-2 * k * γ ^ 2))) ∧
    (∀ C ϵ : ℝ, 0 < ϵ → Real.exp (-C / 8) ≤ 1 / 8 →
      Real.exp (-2 * (⌈C / ϵ ^ 2⌉₊ : ℝ) * (ϵ / 4) ^ 2) ≤ 1 / 8) := by
  refine ⟨thresholdObs_isEffect E hE c, fun ρ hρ => thresholdObs_trace E hE c ρ hρ, ?_,
    fun C ϵ hϵ hC => ceil_bound C ϵ hϵ hC⟩
  intro ρ hρ γ hγ
  have h0 : 0 ≤ (E * ρ).trace.re := trace_mul_re_nonneg E ρ hE.1 hρ.1
  have h1 : (E * ρ).trace.re ≤ 1 := by
    have := trace_mul_re_nonneg (1 - E) ρ hE.2 hρ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2] at this
    simp at this
    linarith
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩
  · rw [thresholdObs_trace E hE c ρ hρ]
    exact upper_tail _ c γ h0 h1 hγ hθ k hk
  · rw [thresholdObs_trace E hE c ρ hρ]
    exact lower_tail _ c γ h0 h1 hγ hθ k hk
