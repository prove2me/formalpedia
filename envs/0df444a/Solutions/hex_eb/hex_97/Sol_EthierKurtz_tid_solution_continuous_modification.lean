-- Prove2me | solution 1 for EthierKurtz.tid_solution_continuous_modification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:10.902721+00:00
-- url     : https://prove2.me/submissions/aaf7991c-5ebe-4275-a1d0-a901a76985fa

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Theorems.hex_ac.hex_67.Thm_LevyStochCalc_Brownian_Continuity_kolmogorovChentsov_modification
import Theorems.hex_a6.hex_ba.Thm_FunctionalInequalities_Analysis_le_mul_exp_of_le_add_integral_readable
import Mathlib


-- ===== C1Calc =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ}

/-- The carré du champ `Σ_{ij} a_ij ∂_i f ∂_j f` in coordinates. -/
noncomputable def carre
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (a x (EuclideanSpace.single j 1)) i *
    (fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))

lemma deriv_contDiff_one {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (deriv ψ) :=
  (contDiff_succ_iff_deriv.mp hψ).2.2

lemma fderiv_comp_apply {ψ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Differentiable ℝ ψ) (hf : Differentiable ℝ f) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => ψ (f z)) y v = deriv ψ (f y) * fderiv ℝ f y v := by
  have : (fun z => ψ (f z)) = ψ ∘ f := rfl
  rw [this, fderiv_comp y (hψ (f y)) (hf y)]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  exact fderiv_eq_deriv_mul

lemma sum_identity {n : ℕ} (A P Q R S : Fin n → Fin n → ℝ) (p1 p2 c : ℝ)
    (hP : ∀ i j, P i j = p2 * S i j) (hQ : ∀ i j, Q i j = p1 * R i j) :
    (1 / 2) * (∑ i, ∑ j, A i j * (P i j + Q i j)) + p1 * c =
      p1 * ((1 / 2) * (∑ i, ∑ j, A i j * R i j) + c) +
        (1 / 2) * p2 * ∑ i, ∑ j, A i j * S i j := by
  have e1 : ∑ i, ∑ j, A i j * (P i j + Q i j) =
      p2 * (∑ i, ∑ j, A i j * S i j) + p1 * ∑ i, ∑ j, A i j * R i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hP, hQ]; ring
  rw [e1]; ring

/-- Chain rule for the diffusion operator. -/
lemma diffusionOperator_comp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b (fun z => ψ (f z)) x =
      deriv ψ (f x) * diffusionOperator a b f x +
        (1 / 2) * deriv (deriv ψ) (f x) * carre a f x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdψ : Differentiable ℝ (deriv ψ) := (deriv_contDiff_one hψ).differentiable one_ne_zero
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfd : ∀ v, Differentiable ℝ (fun y => fderiv ℝ f y v) := fun v =>
    fun y => (hDf.differentiable one_ne_zero y).clm_apply (differentiableAt_const v)
  -- first derivative in direction `e_j`
  have h1 : ∀ v, (fun y => fderiv ℝ (fun z => ψ (f z)) y v) =
      fun y => deriv ψ (f y) * fderiv ℝ f y v := by
    intro v; funext y; exact fderiv_comp_apply hψd hfd y v
  -- second derivative
  have h2 : ∀ v w, fderiv ℝ (fun y => deriv ψ (f y) * fderiv ℝ f y v) x w =
      deriv (deriv ψ) (f x) * fderiv ℝ f x w * fderiv ℝ f x v +
        deriv ψ (f x) * fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
    intro v w
    have hA : DifferentiableAt ℝ (fun y => deriv ψ (f y)) x := (hdψ (f x)).comp x (hfd x)
    rw [fderiv_fun_mul hA (hDfd v x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_comp_apply hdψ hfd x w]
    ring
  unfold diffusionOperator
  simp only [h1, h2]
  rw [fderiv_comp_apply hψd hfd x (b x)]
  unfold carre
  exact sum_identity (fun i j => (a x (EuclideanSpace.single j 1)) i)
    (fun i j => deriv (deriv ψ) (f x) * fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single j 1))
    (fun i j => deriv ψ (f x) *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1))
    (fun i j => fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1))
    (deriv ψ (f x)) (deriv (deriv ψ) (f x)) (fderiv ℝ f x (b x))
    (fun i j => by ring) (fun i j => rfl)


lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

lemma fderiv_apply_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Uniform bounds for `G_u f` and `Γ_u f` over a bounded time interval. -/
lemma exists_gen_bound
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ≥0, u ≤ T → ∀ x,
      |diffusionOperator (fun y => a (u, y)) (fun y => b (u, y)) f x| ≤ M ∧
      |carre (fun y => a (u, y)) f x| ≤ M := by
  obtain ⟨Mab, hMab⟩ := hlocal (Set.Icc 0 T ×ˢ tsupport f) (isCompact_Icc.prod hfc)
  obtain ⟨B1, hB1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hB2 : ∀ j : Fin d, ∃ B, ∀ y,
      ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) y‖ ≤ B := fun j =>
    ((hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((fderiv_apply_smooth hf _).continuous_fderiv (by simp))
  choose B2 hB2 using hB2
  set A := max Mab 0
  set M := (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A +
    ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) with hM
  have hA : 0 ≤ A := le_max_right _ _
  have hM0 : 0 ≤ M := by
    have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
    positivity
  refine ⟨M, hM0, fun u hu x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hab := hMab (u, x) ⟨⟨zero_le, hu⟩, hx⟩
    have ha : ‖a (u, x)‖ ≤ A := hab.1.trans (le_max_left _ _)
    have hb : ‖b (u, x)‖ ≤ A := hab.2.trans (le_max_left _ _)
    have hcoord : ∀ i j, |(a (u, x) (EuclideanSpace.single j 1)) i| ≤ A :=
      fun i j => (coord_le _ i j).trans ha
    have hD1 : ∀ v, |fderiv ℝ f x v| ≤ max B1 0 * ‖v‖ := fun v => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ f x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hB1 x).trans (le_max_left _ _)) (norm_nonneg _))
    have hD1' : ∀ i : Fin d, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ max B1 0 := by
      intro i; have := hD1 (EuclideanSpace.single i 1)
      rwa [PiLp.norm_single, norm_one, mul_one] at this
    have hD2 : ∀ i j : Fin d, |fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)| ≤ max (B2 j) 0 := by
      intro i j
      rw [← Real.norm_eq_abs]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [PiLp.norm_single, norm_one, mul_one]
      exact (hB2 j x).trans (le_max_left _ _)
    constructor
    · unfold diffusionOperator
      refine (abs_add_le _ _).trans ?_
      rw [hM, add_assoc]
      refine add_le_add ?_ (le_add_of_le_of_nonneg ?_ (by positivity))
      · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hcoord i j) (hD2 i j) (abs_nonneg _) hA
      · refine (hD1 _).trans ?_
        exact mul_le_mul_of_nonneg_left hb (le_max_right _ _)
    · unfold carre
      have : ∑ _i : Fin d, ∑ _j : Fin d, A * (max B1 0 * max B1 0) ≤ M := by
        rw [hM]
        have : ∀ j : Fin d, 0 ≤ max (B2 j) 0 := fun j => le_max_right _ _
        have : 0 ≤ max B1 0 := le_max_right _ _
        have : 0 ≤ (1 / 2) * (∑ _i : Fin d, ∑ j : Fin d, A * max (B2 j) 0) + max B1 0 * A := by
          positivity
        linarith
      refine le_trans ?_ this
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hcoord i j) (mul_le_mul (hD1' i) (hD1' j) (abs_nonneg _)
        (le_max_right _ _)) (by positivity) hA
  · have h0 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have h0' : ∀ j : Fin d, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 :=
      fun j => fderiv_of_notMem_tsupport ℝ
        (fun h => hx (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) h))
    unfold diffusionOperator carre
    simp only [h0, h0', ContinuousLinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, abs_zero, and_self]
    exact hM0


lemma measurable_gen
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2) ∧
    Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => carre (fun y => a (z.1, y)) f z.2) := by
  have hcoord : ∀ i j : Fin d, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (a z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp ha
  have hD1 : ∀ v, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 v) :=
    fun v => ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      measurable_snd
  have hD2 : ∀ v w, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ f y v) z.2 w) :=
    fun v w => (((fderiv_apply_smooth hf v).continuous_fderiv (by simp)).clm_apply
      continuous_const).measurable.comp measurable_snd
  have hDb : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fderiv ℝ f z.2 (b z)) := by
    have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        p.1 p.2) := by fun_prop
    exact hc.measurable.comp
      (((hf.continuous_fderiv (by simp)).measurable.comp measurable_snd).prodMk hb)
  constructor
  · unfold diffusionOperator
    refine (measurable_const.mul ?_).add hDb
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul (hD2 _ _)
  · unfold carre
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (hcoord i j).mul ((hD1 _).mul (hD1 _))

end EthierKurtz.C1


-- ===== C1Ident =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Path integral of a space-time function along `X` over `[s,t]`. -/
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)

lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))

lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)

lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {T : ℝ≥0} {M : ℝ}
    (hb : ∀ u : ℝ≥0, u ≤ T → ∀ x, |φ (u, x)| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (w : Ω) : |PI φ X s t w| ≤ M * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := M) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u hu => by
      rw [Set.uIoc_of_le (by exact_mod_cast hst)] at hu
      rw [Real.norm_eq_abs]
      apply hb
      have : u ≤ (T : ℝ) := le_trans hu.2 (by exact_mod_cast htT)
      exact Real.toNNReal_le_iff_le_coe.mpr this)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h

/-- The generator as a space-time function. -/
noncomputable def Gf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun y => a (z.1, y)) (fun y => b (z.1, y)) f z.2

/-- The carré du champ as a space-time function. -/
noncomputable def Cf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  carre (fun y => a (z.1, y)) f z.2

lemma PI_Gf_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w : Ω) :
    PI (Gf a b f) X s t w = ∫ u in (s : ℝ)..(t : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := rfl

/-- The martingale identity with one extra history factor at time `s`. -/
lemma mart_one
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (X t w) - f (X s w) - PI (Gf a b f) X s t w) * g (X s w) ∂P = 0 := by
  have := hX.2.2 f hf hfc s t hst 1 (fun _ => s) (fun _ => le_rfl) (fun _ => g)
  simpa [PI_Gf_eq] using this


lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

/-- Split form of the martingale identity, with one history factor at time `s`. -/
lemma mart_split
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {s t : ℝ≥0} (hst : s ≤ t) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P =
      ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
  have h0 := mart_one a b μ P X hX hF hFc hst g
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hF hFc t
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  have hFb : ∃ B, ∀ x, |F x| ≤ B := by
    obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF.continuous
    exact ⟨B, fun x => (Real.norm_eq_abs _) ▸ hB x⟩
  obtain ⟨B, hB⟩ := hFb
  have hgm : Measurable (fun w => g (X s w)) := g.continuous.measurable.comp hXs
  have hPI : Measurable (PI (Gf a b F) X s t) :=
    measurable_PI hX.1 (measurable_gen a b ha hb hF).1 s t
  have i1 : Integrable (fun w => (F (X t w) - F (X s w)) * g (X s w)) P := by
    refine Integrable.of_bound (C := (B + B) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (((hF.continuous.measurable.comp hXt).sub (hF.continuous.measurable.comp hXs)).mul
        hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (g.norm_coe_le_norm _)
        (norm_nonneg _) (by linarith [le_trans (abs_nonneg _) (hB (X t w))])
  have i2 : Integrable (fun w => PI (Gf a b F) X s t w * g (X s w)) P := by
    refine Integrable.of_bound (C := (M * (t - s)) * ‖g‖) ?_ (ae_of_all _ fun w => ?_)
    · exact (hPI.mul hgm).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w)
        (g.norm_coe_le_norm _) (norm_nonneg _) (le_trans (abs_nonneg _)
          (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w))
  have : ∫ w, (F (X t w) - F (X s w) - PI (Gf a b F) X s t w) * g (X s w) ∂P =
      ∫ w, (F (X t w) - F (X s w)) * g (X s w) ∂P -
        ∫ w, PI (Gf a b F) X s t w * g (X s w) ∂P := by
    rw [← integral_sub i1 i2]; congr 1; funext w; ring
  linarith

lemma hasCompactSupport_pow {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : HasCompactSupport f)
    {m : ℕ} (hm : 1 ≤ m) : HasCompactSupport (fun x => f x ^ m) := by
  apply hfc.mono'
  intro x hx
  apply subset_tsupport
  intro h0
  apply hx
  show f x ^ m = 0
  rw [h0]
  exact zero_pow (by omega)

lemma deriv_pow_fun (m : ℕ) : deriv (fun v : ℝ => v ^ m) = fun v => (m : ℝ) * v ^ (m - 1) := by
  funext v; exact (hasDerivAt_pow m v).deriv

lemma deriv_deriv_pow_fun (m : ℕ) :
    deriv (deriv (fun v : ℝ => v ^ m)) = fun v => (m : ℝ) * ((m - 1 : ℕ) * v ^ (m - 1 - 1)) := by
  rw [deriv_pow_fun]
  funext v; exact ((hasDerivAt_pow (m - 1) v).const_mul (m : ℝ)).deriv

lemma Gf_pow
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Gf a b (fun x => f x ^ m) z =
      (m : ℝ) * f z.2 ^ (m - 1) * Gf a b f z +
        (1 / 2) * ((m : ℝ) * ((m - 1 : ℕ) * f z.2 ^ (m - 1 - 1))) * Cf a f z := by
  unfold Gf Cf
  rw [diffusionOperator_comp (ψ := fun v : ℝ => v ^ m) _ _ (hf.of_le ENat.LEInfty.out)
    (contDiff_id.pow m), deriv_pow_fun,
    ((hasDerivAt_pow (m - 1) (f z.2)).const_mul (m : ℝ)).deriv]

end EthierKurtz.C1


-- ===== C1Moment =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma abs_integral_le_of_abs_le (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} {C : ℝ}
    (h : ∀ w, |g w| ≤ C) : |∫ w, g w ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
    (ae_of_all _ fun w => (Real.norm_eq_abs (g w)).symm ▸ h w)
  simpa using this

/-- bounded continuous function attached to a compactly supported continuous function -/
noncomputable def bcf {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  ofCompactSupport f hf hfc

@[simp] lemma bcf_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) : bcf hf hfc x = f x := rfl

lemma exists_abs_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  exact ⟨max B 0, le_max_right _ _, fun x => ((Real.norm_eq_abs _) ▸ hB x).trans (le_max_left _ _)⟩

section moments

variable (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)

include ha hb hlocal hX in
/-- `E (f(X_t) - f(X_s))^2 ≤ C (t - s)` on bounded time intervals. -/
lemma second_moment {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫ w, (f (X t w) - f (X s w)) ^ 2 ∂P ≤ C * (t - s) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_bound hf.continuous hfc
  obtain ⟨M1, hM10, hM1⟩ := exists_gen_bound a b hlocal hf hfc T
  have hf2 : ContDiff ℝ ∞ (fun x => f x ^ 2) := hf.pow 2
  have hf2c : HasCompactSupport (fun x => f x ^ 2) := hasCompactSupport_pow hfc (by norm_num)
  obtain ⟨M2, hM20, hM2⟩ := exists_gen_bound a b hlocal hf2 hf2c T
  refine ⟨M2 + 2 * (M1 * B), by positivity, fun s t hst htT => ?_⟩
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  have e1 := mart_split a b ha hb hlocal μ P X hX hf2 hf2c hst (BoundedContinuousFunction.const _ 1)
  have e2 := mart_split a b ha hb hlocal μ P X hX hf hfc hst (bcf hf.continuous hfc)
  simp only [BoundedContinuousFunction.const_apply, mul_one, bcf_apply] at e1 e2
  have hfm : Measurable f := hf.continuous.measurable
  have i1 : Integrable (fun w => f (X t w) ^ 2 - f (X s w) ^ 2) P := by
    refine Integrable.of_bound (C := B ^ 2 + B ^ 2) ?_ (ae_of_all _ fun w => ?_)
    · exact (((hfm.comp hXt).pow_const 2).sub ((hfm.comp hXs).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  have i2 : Integrable (fun w => (f (X t w) - f (X s w)) * f (X s w)) P := by
    refine Integrable.of_bound (C := (B + B) * B) ?_ (ae_of_all _ fun w => ?_)
    · exact (((hfm.comp hXt).sub (hfm.comp hXs)).mul (hfm.comp hXs)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (hB _) (abs_nonneg _)
        (by positivity)
  have hsplit : ∫ w, (f (X t w) - f (X s w)) ^ 2 ∂P =
      ∫ w, (f (X t w) ^ 2 - f (X s w) ^ 2) ∂P -
        2 * ∫ w, (f (X t w) - f (X s w)) * f (X s w) ∂P := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2)]
    congr 1; funext w; ring
  rw [hsplit, e1, e2]
  have b1 : |∫ w, PI (Gf a b fun x => f x ^ 2) X s t w ∂P| ≤ M2 * (t - s) :=
    abs_integral_le_of_abs_le P fun w =>
      abs_PI_le (Gf a b fun x => f x ^ 2) X (fun u hu x => (hM2 u hu x).1) hst htT w
  have b2 : |∫ w, PI (Gf a b f) X s t w * f (X s w) ∂P| ≤ M1 * (t - s) * B :=
    abs_integral_le_of_abs_le P fun w => by
      rw [abs_mul]
      exact mul_le_mul (abs_PI_le (Gf a b f) X (fun u hu x => (hM1 u hu x).1) hst htT w)
        (hB _) (abs_nonneg _) (mul_nonneg hM10 (sub_nonneg.mpr (by exact_mod_cast hst)))
  have hts : (0 : ℝ) ≤ t - s := sub_nonneg.mpr (by exact_mod_cast hst)
  have := abs_le.mp b1
  have := abs_le.mp b2
  nlinarith


include hX in
lemma ii_path {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) {T : ℝ≥0} {M : ℝ}
    (hbd : ∀ u : ℝ≥0, u ≤ T → ∀ x, |φ (u, x)| ≤ M) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (w : Ω) : IntervalIntegrable (fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) volume s t := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst']
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne ?_ ?_
  · exact ((measurable_path hX.1 hφ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact hbd _ (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (by exact_mod_cast htT))) _

omit [MeasurableSpace Ω] in
lemma ii_of_meas_bound {s t C : ℝ} (hst : s ≤ t) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ u ∈ Set.Icc s t, |g u| ≤ C) : IntervalIntegrable g volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
    hg.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact ae_of_all _ fun u hu => (Real.norm_eq_abs _).symm ▸ hb u hu

omit [MeasurableSpace Ω] in
lemma psi_pt {v G C B M K : ℝ} (hv : |v| ≤ 2 * B) (hG : |G| ≤ M) (hC : |C| ≤ M)
    (hK : K = 4 * (2 * B) * M + 6 * M) :
    |4 * v ^ 3 * G + 6 * v ^ 2 * C| ≤ K * v ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hG
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have h1 : |4 * v ^ 3 * G| ≤ 4 * (2 * B) * M * v ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow, pow_succ, abs_of_pos (by norm_num : (0:ℝ) < 4), ← sq_abs v]
    have : |v| ^ 2 * |v| * |G| ≤ |v| ^ 2 * (2 * B) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hG (abs_nonneg _)
        (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hv))
    nlinarith
  have h2 : |6 * v ^ 2 * C| ≤ 6 * M * v ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_nonneg hv2]
    nlinarith
  rw [hK]
  calc _ ≤ |4 * v ^ 3 * G| + |6 * v ^ 2 * C| := abs_add_le _ _
    _ ≤ _ := by nlinarith

lemma measurable_iint {h : ℝ → Ω → ℝ} (hm : Measurable (fun p : ℝ × Ω => h p.1 p.2))
    (a c : ℝ) : Measurable (fun w => ∫ u in a..c, h u w) := by
  have hsm : StronglyMeasurable (Function.uncurry h) := hm.stronglyMeasurable
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc a c))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc c a))).measurable)

lemma fubini_bound (P : Measure Ω) [IsProbabilityMeasure P] {h : ℝ → Ω → ℝ}
    (hm : Measurable (fun p : ℝ × Ω => h p.1 p.2)) {C0 : ℝ} (hb : ∀ u w, |h u w| ≤ C0)
    {s t D : ℝ} (hst : s ≤ t) (hE : ∀ u ∈ Set.Ioc s t, ∫ w, h u w ∂P ≤ D) :
    ∫ w, (∫ u in s..t, h u w) ∂P ≤ D * (t - s) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  have hint : Integrable (Function.uncurry (fun (w : Ω) (u : ℝ) => h u w))
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ C0 (ae_of_all _ fun p => ?_)
    · exact (hm.comp measurable_swap).aestronglyMeasurable
    · exact (Real.norm_eq_abs _).symm ▸ hb p.2 p.1
  rw [integral_integral_swap hint]
  calc ∫ u in Set.Ioc s t, ∫ w, h u w ∂P ≤ ∫ _ in Set.Ioc s t, D := by
        apply setIntegral_mono_on _ (integrable_const D) measurableSet_Ioc hE
        exact hint.integral_prod_right
    _ = D * (t - s) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_comm]

lemma inner_bound (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {G Cc : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hG : Measurable G) (hC : Measurable Cc)
    {M1 : ℝ} {T : ℝ≥0} (hM1 : ∀ u : ℝ≥0, u ≤ T → ∀ x, |G (u, x)| ≤ M1 ∧ |Cc (u, x)| ≤ M1)
    {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) {K : ℝ} (hK : K = 4 * (2 * B) * M1 + 6 * M1)
    (w : Ω) :
    |∫ u in (s : ℝ)..(t : ℝ), (4 * (f (X u.toNNReal w) - f (X s w)) ^ 3 *
        G (u.toNNReal, X u.toNNReal w) +
      6 * (f (X u.toNNReal w) - f (X s w)) ^ 2 * Cc (u.toNNReal, X u.toNNReal w))| ≤
      ∫ u in (s : ℝ)..(t : ℝ), K * (f (X u.toNNReal w) - f (X s w)) ^ 2 := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0 (zero_le) 0).1
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h1 : Measurable (fun u : ℝ => f (X u.toNNReal w)) :=
    (measurable_path hXm (φ := fun z => f z.2) (hfm.comp measurable_snd)).comp
      (measurable_id.prodMk measurable_const)
  have h2 : Measurable (fun u : ℝ => G (u.toNNReal, X u.toNNReal w)) :=
    (measurable_path hXm (φ := G) hG).comp (measurable_id.prodMk measurable_const)
  have h3 : Measurable (fun u : ℝ => Cc (u.toNNReal, X u.toNNReal w)) :=
    (measurable_path hXm (φ := Cc) hC).comp (measurable_id.prodMk measurable_const)
  have hψm : Measurable (fun u : ℝ => 4 * (f (X u.toNNReal w) - f (X s w)) ^ 3 *
        G (u.toNNReal, X u.toNNReal w) +
      6 * (f (X u.toNNReal w) - f (X s w)) ^ 2 * Cc (u.toNNReal, X u.toNNReal w)) :=
    ((measurable_const.mul ((h1.sub measurable_const).pow_const 3)).mul h2).add
      ((measurable_const.mul ((h1.sub measurable_const).pow_const 2)).mul h3)
  have hFub : ∀ u : ℝ, |f (X u.toNNReal w) - f (X s w)| ≤ 2 * B := fun u =>
    (abs_sub _ _).trans (by linarith [hB (X u.toNNReal w), hB (X s w)])
  have hpt : ∀ u ∈ Set.Icc (s : ℝ) t,
      |4 * (f (X u.toNNReal w) - f (X s w)) ^ 3 * G (u.toNNReal, X u.toNNReal w) +
        6 * (f (X u.toNNReal w) - f (X s w)) ^ 2 * Cc (u.toNNReal, X u.toNNReal w)| ≤
      K * (f (X u.toNNReal w) - f (X s w)) ^ 2 := by
    intro u hu
    have hu' : u.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (by exact_mod_cast htT))
    obtain ⟨hGb, hCb⟩ := hM1 u.toNNReal hu' (X u.toNNReal w)
    exact psi_pt (hFub u) hGb hCb hK
  have hsq : Measurable (fun u : ℝ => K * (f (X u.toNNReal w) - f (X s w)) ^ 2) :=
    measurable_const.mul ((h1.sub measurable_const).pow_const 2)
  have hsqb : ∀ u ∈ Set.Icc (s : ℝ) t,
      |K * (f (X u.toNNReal w) - f (X s w)) ^ 2| ≤ K * (2 * B) ^ 2 := by
    intro u _
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hFub u) 2
  refine (intervalIntegral.abs_integral_le_integral_abs hst').trans ?_
  apply intervalIntegral.integral_mono_on hst'
  · refine ii_of_meas_bound hst' hψm.abs (C := K * (2 * B) ^ 2) fun u hu => ?_
    rw [abs_abs]
    exact (hpt u hu).trans ((le_abs_self _).trans (hsqb u hu))
  · exact ii_of_meas_bound hst' hsq hsqb
  · exact hpt

set_option maxHeartbeats 1000000 in
include ha hb hlocal hX in
/-- `E (f(X_t) - f(X_s))^4 ≤ C (t - s)^2` on bounded time intervals. -/
lemma fourth_moment {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (T : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫ w, (f (X t w) - f (X s w)) ^ 4 ∂P ≤ C * (t - s) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_bound hf.continuous hfc
  obtain ⟨M1, hM10, hM1⟩ := exists_gen_bound a b hlocal hf hfc T
  obtain ⟨C2, hC20, hC2⟩ := second_moment a b ha hb hlocal μ P X hX hf hfc T
  set K := 4 * (2 * B) * M1 + 6 * M1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * C2, by positivity, fun s t hst htT => ?_⟩
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hts : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst'
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  have hfm : Measurable f := hf.continuous.measurable
  have hfn : Continuous (fun x => -f x) := hf.continuous.neg
  have hfnc : HasCompactSupport (fun x => -f x) := hfc.neg
  set gn := bcf hfn hfnc
  -- the four split identities
  have hpow : ∀ m : ℕ, 1 ≤ m →
      ∫ w, (f (X t w) ^ m - f (X s w) ^ m) * (-f (X s w)) ^ (4 - m) ∂P =
        ∫ w, PI (Gf a b fun x => f x ^ m) X s t w * (-f (X s w)) ^ (4 - m) ∂P := by
    intro m hm
    have := mart_split a b ha hb hlocal μ P X hX (hf.pow m) (hasCompactSupport_pow hfc hm) hst
      (gn ^ (4 - m))
    simpa [gn, BoundedContinuousFunction.coe_pow, Pi.pow_apply] using this
  -- pointwise expressions
  set Fu : ℝ → Ω → ℝ := fun u w => f (X u.toNNReal w)
  set ψ : Ω → ℝ → ℝ := fun w u =>
    4 * (Fu u w - f (X s w)) ^ 3 * Gf a b f (u.toNNReal, X u.toNNReal w) +
      6 * (Fu u w - f (X s w)) ^ 2 * Cf a f (u.toNNReal, X u.toNNReal w)
  have hGm := (measurable_gen a b ha hb hf).1
  have hCm := (measurable_gen a b ha hb hf).2
  have hGfm : Measurable (Gf a b f) := hGm
  have hCfm : Measurable (Cf a f) := hCm
  have hFpath : Measurable (fun p : ℝ × Ω => f (X p.1.toNNReal p.2)) :=
    measurable_path hX.1 (φ := fun z => f z.2) (hfm.comp measurable_snd)
  -- interval integrability helpers
  have iiG : ∀ (m : ℕ) (w : Ω), IntervalIntegrable
      (fun u : ℝ => Gf a b (fun x => f x ^ m) (u.toNNReal, X u.toNNReal w)) volume s t := by
    intro m w
    by_cases hm : 1 ≤ m
    · obtain ⟨Mm, -, hMm⟩ := exists_gen_bound a b hlocal (hf.pow m) (hasCompactSupport_pow hfc hm) T
      exact ii_path a b μ P X hX (measurable_gen a b ha hb (hf.pow m)).1
        (fun u hu x => (hMm u hu x).1) hst htT w
    · have hm0 : m = 0 := by omega
      subst hm0
      have : (fun u : ℝ => Gf a b (fun x => f x ^ 0) (u.toNNReal, X u.toNNReal w)) =
          fun _ => 0 := by
        funext u
        simp only [pow_zero]
        unfold Gf diffusionOperator
        simp
      rw [this]; exact intervalIntegrable_const
  -- combination identity, pointwise in `w`
  have hcomb : ∀ w, PI (Gf a b fun x => f x ^ 1) X s t w * (4 * (-f (X s w)) ^ 3) +
      PI (Gf a b fun x => f x ^ 2) X s t w * (6 * (-f (X s w)) ^ 2) +
      PI (Gf a b fun x => f x ^ 3) X s t w * (4 * (-f (X s w)) ^ 1) +
      PI (Gf a b fun x => f x ^ 4) X s t w * (-f (X s w)) ^ 0 =
        ∫ u in (s : ℝ)..(t : ℝ), ψ w u := by
    intro w
    unfold PI
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((iiG 1 w).mul_const _) ((iiG 2 w).mul_const _),
      ← intervalIntegral.integral_add (((iiG 1 w).mul_const _).add ((iiG 2 w).mul_const _))
        ((iiG 3 w).mul_const _),
      ← intervalIntegral.integral_add ((((iiG 1 w).mul_const _).add ((iiG 2 w).mul_const _)).add
        ((iiG 3 w).mul_const _)) ((iiG 4 w).mul_const _)]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [ψ, Fu, Gf_pow a b hf]
    push_cast
    ring
  -- integrability helpers
  have intg : ∀ {g : Ω → ℝ} {C : ℝ}, Measurable g → (∀ w, |g w| ≤ C) → Integrable g P :=
    fun {g} {C} hm hC => Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hC w)
  have hFs : ∀ w, |f (X s w)| ≤ B := fun w => hB _
  have hFt : ∀ w, |f (X t w)| ≤ B := fun w => hB _
  have hpowb : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin d)), |f x ^ m| ≤ B ^ m := fun m x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) m
  have hnegb : ∀ (k : ℕ) (w : Ω), |(-f (X s w)) ^ k| ≤ B ^ k := fun k w => by
    rw [abs_pow, abs_neg]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) k
  have iL : ∀ m k : ℕ, Integrable
      (fun w => (f (X t w) ^ m - f (X s w) ^ m) * (-f (X s w)) ^ k) P := by
    intro m k
    refine intg (C := (B ^ m + B ^ m) * B ^ k) ?_ (fun w => ?_)
    · exact (((hfm.comp hXt).pow_const m).sub ((hfm.comp hXs).pow_const m)).mul
        ((hfm.comp hXs).neg.pow_const k)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hpowb _ _) (hpowb _ _))) (hnegb k w)
        (abs_nonneg _) (by positivity)
  have iR : ∀ m k : ℕ, 1 ≤ m → Integrable
      (fun w => PI (Gf a b fun x => f x ^ m) X s t w * (-f (X s w)) ^ k) P := by
    intro m k hm
    obtain ⟨Mm, hMm0, hMm⟩ := exists_gen_bound a b hlocal (hf.pow m) (hasCompactSupport_pow hfc hm) T
    refine intg (C := Mm * (t - s) * B ^ k) ?_ (fun w => ?_)
    · exact (measurable_PI hX.1 (measurable_gen a b ha hb (hf.pow m)).1 s t).mul
        ((hfm.comp hXs).neg.pow_const k)
    · rw [abs_mul]
      exact mul_le_mul (abs_PI_le _ X (fun u hu x => (hMm u hu x).1) hst htT w) (hnegb k w)
        (abs_nonneg _) (by positivity)
  -- expand the fourth moment
  have hexp : ∫ w, (f (X t w) - f (X s w)) ^ 4 ∂P =
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), ψ w u) ∂P := by
    have e : ∀ w, (f (X t w) - f (X s w)) ^ 4 =
        (f (X t w) ^ 1 - f (X s w) ^ 1) * (-f (X s w)) ^ (4 - 1) * 4 +
        (f (X t w) ^ 2 - f (X s w) ^ 2) * (-f (X s w)) ^ (4 - 2) * 6 +
        (f (X t w) ^ 3 - f (X s w) ^ 3) * (-f (X s w)) ^ (4 - 3) * 4 +
        (f (X t w) ^ 4 - f (X s w) ^ 4) * (-f (X s w)) ^ (4 - 4) := fun w => by
      norm_num; ring
    have iL1 := (iL 1 (4 - 1)).mul_const (4 : ℝ)
    have iL2 := (iL 2 (4 - 2)).mul_const (6 : ℝ)
    have iL3 := (iL 3 (4 - 3)).mul_const (4 : ℝ)
    have iL4 := iL 4 (4 - 4)
    have iR1 := (iR 1 (4 - 1) le_rfl).mul_const (4 : ℝ)
    have iR2 := (iR 2 (4 - 2) (by norm_num)).mul_const (6 : ℝ)
    have iR3 := (iR 3 (4 - 3) (by norm_num)).mul_const (4 : ℝ)
    have iR4 := iR 4 (4 - 4) (by norm_num)
    calc _ = ∫ w, ((f (X t w) ^ 1 - f (X s w) ^ 1) * (-f (X s w)) ^ (4 - 1) * 4 +
          (f (X t w) ^ 2 - f (X s w) ^ 2) * (-f (X s w)) ^ (4 - 2) * 6 +
          (f (X t w) ^ 3 - f (X s w) ^ 3) * (-f (X s w)) ^ (4 - 3) * 4 +
          (f (X t w) ^ 4 - f (X s w) ^ 4) * (-f (X s w)) ^ (4 - 4)) ∂P :=
          integral_congr_ae (ae_of_all _ fun w => e w)
      _ = (∫ w, (f (X t w) ^ 1 - f (X s w) ^ 1) * (-f (X s w)) ^ (4 - 1) ∂P) * 4 +
          (∫ w, (f (X t w) ^ 2 - f (X s w) ^ 2) * (-f (X s w)) ^ (4 - 2) ∂P) * 6 +
          (∫ w, (f (X t w) ^ 3 - f (X s w) ^ 3) * (-f (X s w)) ^ (4 - 3) ∂P) * 4 +
          ∫ w, (f (X t w) ^ 4 - f (X s w) ^ 4) * (-f (X s w)) ^ (4 - 4) ∂P := by
          rw [integral_add, integral_add, integral_add, integral_mul_const, integral_mul_const,
            integral_mul_const]
          all_goals first | exact (iL1.fun_add iL2).fun_add iL3 | exact iL4 | exact iL1.fun_add iL2 | exact iL3 | exact iL1 | exact iL2
      _ = (∫ w, PI (Gf a b fun x => f x ^ 1) X s t w * (-f (X s w)) ^ (4 - 1) ∂P) * 4 +
          (∫ w, PI (Gf a b fun x => f x ^ 2) X s t w * (-f (X s w)) ^ (4 - 2) ∂P) * 6 +
          (∫ w, PI (Gf a b fun x => f x ^ 3) X s t w * (-f (X s w)) ^ (4 - 3) ∂P) * 4 +
          ∫ w, PI (Gf a b fun x => f x ^ 4) X s t w * (-f (X s w)) ^ (4 - 4) ∂P := by
          rw [hpow 1 le_rfl, hpow 2 (by norm_num), hpow 3 (by norm_num), hpow 4 (by norm_num)]
      _ = ∫ w, (PI (Gf a b fun x => f x ^ 1) X s t w * (-f (X s w)) ^ (4 - 1) * 4 +
          PI (Gf a b fun x => f x ^ 2) X s t w * (-f (X s w)) ^ (4 - 2) * 6 +
          PI (Gf a b fun x => f x ^ 3) X s t w * (-f (X s w)) ^ (4 - 3) * 4 +
          PI (Gf a b fun x => f x ^ 4) X s t w * (-f (X s w)) ^ (4 - 4)) ∂P := by
          rw [integral_add, integral_add, integral_add, integral_mul_const, integral_mul_const,
            integral_mul_const]
          all_goals first | exact (iR1.fun_add iR2).fun_add iR3 | exact iR4 | exact iR1.fun_add iR2 | exact iR3 | exact iR1 | exact iR2
      _ = _ := by
          apply integral_congr_ae (ae_of_all _ fun w => ?_)
          rw [← hcomb w]
          norm_num
          ring
  -- pointwise bound on the inner integral
  have hψb : ∀ w, |∫ u in (s : ℝ)..(t : ℝ), ψ w u| ≤
      ∫ u in (s : ℝ)..(t : ℝ), K * (Fu u w - f (X s w)) ^ 2 := fun w =>
    inner_bound X hX.1 hfm hB hGfm hCfm hM1 hst htT hK w
  rw [hexp]
  have hb1 : ∀ u w, |K * (Fu u w - f (X s w)) ^ 2| ≤ K * (2 * B) ^ 2 := by
    intro u w
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (by linarith [hB (X u.toNNReal w), hB (X s w)])) 2
  have hm1 : Measurable (fun p : ℝ × Ω => K * (Fu p.1 p.2 - f (X s p.2)) ^ 2) :=
    measurable_const.mul ((hFpath.sub ((hfm.comp hXs).comp measurable_snd)).pow_const 2)
  have hFub' : ∀ w, |∫ u in (s : ℝ)..(t : ℝ), K * (Fu u w - f (X s w)) ^ 2| ≤
      K * (2 * B) ^ 2 * |(t : ℝ) - s| := fun w => by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
      (Real.norm_eq_abs _).symm ▸ hb1 u w
  have hψmeas : Measurable (fun w => ∫ u in (s : ℝ)..(t : ℝ), ψ w u) := by
    apply measurable_iint (h := fun u w => ψ w u)
    have hG2 := measurable_path hX.1 (φ := Gf a b f) hGfm
    have hC2 := measurable_path hX.1 (φ := Cf a f) hCfm
    have hd : Measurable (fun p : ℝ × Ω => Fu p.1 p.2 - f (X s p.2)) :=
      hFpath.sub ((hfm.comp hXs).comp measurable_snd)
    exact ((measurable_const.mul (hd.pow_const 3)).mul hG2).add
      ((measurable_const.mul (hd.pow_const 2)).mul hC2)
  have step1 : ∫ w, (∫ u in (s : ℝ)..(t : ℝ), ψ w u) ∂P ≤
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), K * (Fu u w - f (X s w)) ^ 2) ∂P := by
    apply integral_mono
    · refine Integrable.of_bound hψmeas.aestronglyMeasurable (K * (2 * B) ^ 2 * |(t : ℝ) - s|)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]; exact (hψb w).trans ((le_abs_self _).trans (hFub' w))
    · exact Integrable.of_bound (measurable_iint hm1 _ _).aestronglyMeasurable
        (K * (2 * B) ^ 2 * |(t : ℝ) - s|) (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hFub' w)
    · exact fun w => (le_abs_self _).trans (hψb w)
  have step2 : ∫ w, (∫ u in (s : ℝ)..(t : ℝ), K * (Fu u w - f (X s w)) ^ 2) ∂P ≤
      (K * (C2 * (t - s))) * (t - s) := by
    apply fubini_bound P hm1 hb1 hst'
    intro u hu
    have hus : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans s.2 hu.1.le)]; exact hu.1.le
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    refine (hC2 s u.toNNReal hus (hut.trans htT)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC20
    have : ((u.toNNReal : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hut
    linarith
  calc _ ≤ _ := step1.trans step2
    _ = K * C2 * (t - s) ^ 2 := by ring

end moments

end EthierKurtz.C1


-- ===== C1Lyap =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace EthierKurtz.C1

/-- cutoff derivative: `1` on `(-∞, R]`, `0` on `[2R, ∞)`, smooth and nonincreasing -/
noncomputable def phiR (R : ℝ) (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - R) / R)

/-- concave truncation of the identity at level `R` -/
noncomputable def psiR (R : ℝ) (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, phiR R s

variable {R : ℝ}

lemma phiR_contDiff : ContDiff ℝ ∞ (phiR R) := by
  unfold phiR
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

lemma phiR_continuous : Continuous (phiR R) := phiR_contDiff.continuous

lemma phiR_nonneg (s : ℝ) : 0 ≤ phiR R s := by
  unfold phiR; linarith [Real.smoothTransition.le_one ((s - R) / R)]

lemma phiR_le_one (s : ℝ) : phiR R s ≤ 1 := by
  unfold phiR; linarith [Real.smoothTransition.nonneg ((s - R) / R)]

lemma phiR_antitone (hR : 0 < R) : Antitone (phiR R) := by
  intro x y hxy
  unfold phiR
  have : (x - R) / R ≤ (y - R) / R := div_le_div_of_nonneg_right (by linarith) hR.le
  linarith [Real.smoothTransition.monotone this]

lemma phiR_eq_one (hR : 0 < R) {s : ℝ} (hs : s ≤ R) : phiR R s = 1 := by
  unfold phiR
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]
  ring

lemma phiR_eq_zero (hR : 0 < R) {s : ℝ} (hs : 2 * R ≤ s) : phiR R s = 0 := by
  unfold phiR
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hR]; linarith)]
  ring

lemma psiR_hasDerivAt (v : ℝ) : HasDerivAt (psiR R) (phiR R v) v :=
  (phiR_continuous.integral_hasStrictDerivAt 0 v).hasDerivAt

lemma psiR_deriv : deriv (psiR R) = phiR R := by
  funext v; exact (psiR_hasDerivAt v).deriv

lemma psiR_differentiable : Differentiable ℝ (psiR R) := fun v =>
  (psiR_hasDerivAt v).differentiableAt

lemma psiR_contDiff : ContDiff ℝ ∞ (psiR R) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨psiR_differentiable, by rw [psiR_deriv]; exact phiR_contDiff⟩

lemma psiR_deriv2_nonpos (hR : 0 < R) (v : ℝ) : deriv (deriv (psiR R)) v ≤ 0 := by
  rw [psiR_deriv]; exact (phiR_antitone hR).deriv_nonpos

lemma psiR_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ psiR R v :=
  intervalIntegral.integral_nonneg hv fun s _ => phiR_nonneg s

lemma psiR_le {v : ℝ} (hv : 0 ≤ v) : psiR R v ≤ v := by
  unfold psiR
  calc (∫ s in (0 : ℝ)..v, phiR R s) ≤ ∫ s in (0 : ℝ)..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hv (phiR_continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun s _ => phiR_le_one s
    _ = v := by simp

lemma psiR_ge_min (hR : 0 < R) {v : ℝ} (hv : 0 ≤ v) : min v R ≤ psiR R v := by
  unfold psiR
  rcases le_total v R with h | h
  · rw [min_eq_left h]
    have : (∫ s in (0 : ℝ)..v, phiR R s) = ∫ s in (0 : ℝ)..v, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hv] at hs; exact phiR_eq_one hR (hs.2.trans h)
    rw [this]; simp
  · rw [min_eq_right h]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
      (phiR_continuous.intervalIntegrable _ _) (phiR_continuous.intervalIntegrable _ _)]
    have h1 : (∫ s in (0 : ℝ)..R, phiR R s) = R := by
      have : (∫ s in (0 : ℝ)..R, phiR R s) = ∫ s in (0 : ℝ)..R, (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hR.le] at hs; exact phiR_eq_one hR hs.2
      rw [this]; simp
    have h2 : 0 ≤ ∫ s in R..v, phiR R s :=
      intervalIntegral.integral_nonneg h fun s _ => phiR_nonneg s
    linarith

lemma phiR_mul_le_psiR (hR : 0 < R) {v : ℝ} (hv : 0 ≤ v) : phiR R v * v ≤ psiR R v := by
  unfold psiR
  calc phiR R v * v = ∫ s in (0 : ℝ)..v, phiR R v := by simp [mul_comm]
    _ ≤ ∫ s in (0 : ℝ)..v, phiR R s :=
        intervalIntegral.integral_mono_on hv intervalIntegrable_const
          (phiR_continuous.intervalIntegrable _ _) fun s hs => phiR_antitone hR hs.2

lemma psiR_const (hR : 0 < R) {v : ℝ} (hv : 2 * R ≤ v) : psiR R v = psiR R (2 * R) := by
  unfold psiR
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * R)
    (phiR_continuous.intervalIntegrable _ _) (phiR_continuous.intervalIntegrable _ _)]
  have : (∫ s in (2 * R)..v, phiR R s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hv] at hs; exact phiR_eq_zero hR hs.1]
    simp
  rw [this, add_zero]


variable {d : ℕ}

/-- the Lyapunov function `1 + |x|^2` -/
noncomputable def Vf (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 + ‖x‖ ^ 2

lemma Vf_hasFDerivAt (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Vf (d := d)) (2 • innerSL ℝ x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1

lemma fderiv_Vf (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Vf (d := d)) x v = 2 * inner ℝ x v := by
  rw [(Vf_hasFDerivAt x).fderiv]; simp

lemma fderiv2_Vf (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ (Vf (d := d)) y v) x w = 2 * inner ℝ v w := by
  have : (fun y => fderiv ℝ (Vf (d := d)) y v) = fun y => (2 • innerSL ℝ v) y := by
    funext y; rw [fderiv_Vf]; simp [real_inner_comm]
  rw [this, ContinuousLinearMap.fderiv]; simp

lemma fderiv2_Vf' (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => 2 * inner ℝ y v) x w = 2 * inner ℝ v w := by
  have : (fun y : EuclideanSpace ℝ (Fin d) => 2 * inner ℝ y v) = fun y => (2 • innerSL ℝ v) y := by
    funext y; simp [real_inner_comm]
  rw [this, ContinuousLinearMap.fderiv]; simp

lemma Vf_contDiff : ContDiff ℝ ∞ (Vf (d := d)) := by
  unfold Vf; exact contDiff_const.add (contDiff_norm_sq ℝ)

lemma Vf_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < Vf x := by unfold Vf; positivity

lemma inner_single_single (i j : Fin d) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single_apply, eq_comm]

lemma gen_Vf (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b Vf x =
      (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) + 2 * inner ℝ x (b x) := by
  unfold diffusionOperator
  simp only [fderiv_Vf]
  simp only [fderiv2_Vf', inner_single_single]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · simp only [if_true]; ring
  · intro j _ hj; simp [hj]
  · simp

lemma sum_single_eq (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [PiLp.single_apply, Ne.symm hj]
  · simp

lemma inner_eq_sum (u v : EuclideanSpace ℝ (Fin d)) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

lemma carre_Vf (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    carre a Vf x = 4 * inner ℝ x (a x x) := by
  unfold carre
  simp only [fderiv_Vf, EuclideanSpace.inner_single_right, one_mul]
  conv_rhs => rw [show a x x = a x (∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ)) from by
    rw [← sum_single_eq]]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_eq_sum, conj_trivial]
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  ring


/-- The Lyapunov test function `ψ_R(V) - ψ_R(2R)`. -/
noncomputable def lyapF (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  psiR R (Vf x) - psiR R (2 * R)

lemma lyapF_contDiff : ContDiff ℝ ∞ (lyapF (d := d) R) := by
  unfold lyapF; exact (psiR_contDiff.comp Vf_contDiff).sub contDiff_const

lemma lyapF_hasCompactSupport (hR : 0 < R) : HasCompactSupport (lyapF (d := d) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * R)))
  intro x hx
  unfold lyapF
  rw [psiR_const hR, sub_self]
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  unfold Vf
  have h1 : Real.sqrt (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
  rw [Real.sq_sqrt (by linarith)] at h1
  linarith

/-- Generator bound for the Lyapunov test function. -/
lemma gen_lyapF_le (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hnonneg : ∀ y u, 0 ≤ inner ℝ u (a y u)) {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ y, ‖a y‖ ≤ K * (1 + ‖y‖ ^ 2) ∧ inner ℝ y (b y) ≤ K * (1 + ‖y‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b (lyapF R) x ≤ (d + 2) * K * psiR R (Vf x) := by
  have hψ : ContDiff ℝ 2 (fun v => psiR R v - psiR R (2 * R)) :=
    (psiR_contDiff.sub contDiff_const).of_le ENat.LEInfty.out
  have hd1 : deriv (fun v => psiR R v - psiR R (2 * R)) = phiR R := by
    funext v; rw [deriv_sub_const, psiR_deriv]
  have e := diffusionOperator_comp a b (Vf_contDiff.of_le ENat.LEInfty.out) hψ x
  have hF : (fun z => psiR R (Vf z) - psiR R (2 * R)) = lyapF (d := d) R := rfl
  rw [hF] at e
  rw [e, hd1, gen_Vf, carre_Vf]
  have hcar : 0 ≤ 4 * inner ℝ x (a x x) := by have := hnonneg x x; positivity
  have hdd : deriv (phiR R) (Vf x) ≤ 0 := (phiR_antitone hR).deriv_nonpos
  have h2 : (1 / 2) * deriv (phiR R) (Vf x) * (4 * inner ℝ x (a x x)) ≤ 0 := by
    have : (1 / 2 : ℝ) * deriv (phiR R) (Vf x) ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg this hcar
  have htr : (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) ≤ d * (K * Vf x) := by
    calc (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) ≤ ∑ _i : Fin d, ‖a x‖ :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (coord_le _ i i)
      _ = d * ‖a x‖ := by simp
      _ ≤ d * (K * Vf x) := mul_le_mul_of_nonneg_left (hgr x).1 (Nat.cast_nonneg _)
  have hGV : (∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) + 2 * inner ℝ x (b x) ≤
      (d + 2) * K * Vf x := by
    have := (hgr x).2
    unfold Vf at htr ⊢
    nlinarith
  have hphi0 := phiR_nonneg (R := R) (Vf x)
  have hpsi := phiR_mul_le_psiR hR (Vf_pos x).le
  have h1 : phiR R (Vf x) * ((∑ i : Fin d, (a x (EuclideanSpace.single i 1)) i) +
      2 * inner ℝ x (b x)) ≤ (d + 2) * K * psiR R (Vf x) := by
    calc _ ≤ phiR R (Vf x) * ((d + 2) * K * Vf x) := mul_le_mul_of_nonneg_left hGV hphi0
      _ = (d + 2) * K * (phiR R (Vf x) * Vf x) := by ring
      _ ≤ (d + 2) * K * psiR R (Vf x) := mul_le_mul_of_nonneg_left hpsi (by positivity)
  linarith

end EthierKurtz.C1


-- ===== C1Super =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma fubini_eq (P : Measure Ω) [IsFiniteMeasure P] {h : ℝ → Ω → ℝ}
    (hm : Measurable (fun p : ℝ × Ω => h p.1 p.2)) {C0 : ℝ} (hb : ∀ u w, |h u w| ≤ C0)
    {s t : ℝ} (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, h u w) ∂P = ∫ u in s..t, (∫ w, h u w ∂P) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  have hint : Integrable (Function.uncurry (fun (w : Ω) (u : ℝ) => h u w))
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ C0 (ae_of_all _ fun p => ?_)
    · exact (hm.comp measurable_swap).aestronglyMeasurable
    · exact (Real.norm_eq_abs _).symm ▸ hb p.2 p.1
  exact integral_integral_swap hint


lemma measurable_hist {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Measurable (fun w => ∏ i, h i (X (r i) w)) :=
  Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hXm (r i))

lemma abs_hist_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (w : Ω) :
    |∏ i, h i (X (r i) w)| ≤ ∏ i, ‖h i‖ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
    (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _

/-- Split form of the martingale identity with a general product history. -/
lemma mart_split_hist
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (F (X t w) - F (X s w)) * ∏ i, h i (X (r i) w) ∂P =
      ∫ w, PI (Gf a b F) X s t w * ∏ i, h i (X (r i) w) ∂P := by
  have h0 : ∫ w, (F (X t w) - F (X s w) - PI (Gf a b F) X s t w) *
      ∏ i, h i (X (r i) w) ∂P = 0 := by
    have := hX.2.2 F hF hFc s t hst n r hr h
    simpa [PI_Gf_eq] using this
  obtain ⟨M, -, hM⟩ := exists_gen_bound a b hlocal hF hFc t
  have hXs := measurable_eval' hX.1 s
  have hXt := measurable_eval' hX.1 t
  obtain ⟨B, -, hB⟩ := exists_abs_bound hF.continuous hFc
  have hHm := measurable_hist hX.1 r h
  have hPI : Measurable (PI (Gf a b F) X s t) :=
    measurable_PI hX.1 (measurable_gen a b ha hb hF).1 s t
  have i1 : Integrable (fun w => (F (X t w) - F (X s w)) * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound ?_ ((B + B) * ∏ i, ‖h i‖) (ae_of_all _ fun w => ?_)
    · exact (((hF.continuous.measurable.comp hXt).sub (hF.continuous.measurable.comp hXs)).mul
        hHm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (abs_hist_le X r h w)
        (abs_nonneg _) (by linarith [le_trans (abs_nonneg _) (hB (X t w))])
  have i2 : Integrable (fun w => PI (Gf a b F) X s t w * ∏ i, h i (X (r i) w)) P := by
    refine Integrable.of_bound ?_ ((M * (t - s)) * ∏ i, ‖h i‖) (ae_of_all _ fun w => ?_)
    · exact (hPI.mul hHm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w)
        (abs_hist_le X r h w) (abs_nonneg _) (le_trans (abs_nonneg _)
          (abs_PI_le (Gf a b F) X (fun u hu x => (hM u hu x).1) hst le_rfl w))
  have : ∫ w, (F (X t w) - F (X s w) - PI (Gf a b F) X s t w) * ∏ i, h i (X (r i) w) ∂P =
      ∫ w, (F (X t w) - F (X s w)) * ∏ i, h i (X (r i) w) ∂P -
        ∫ w, PI (Gf a b F) X s t w * ∏ i, h i (X (r i) w) ∂P := by
    rw [← integral_sub i1 i2]; congr 1; funext w; ring
  linarith


lemma psiV_bound {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ psiR R (Vf x) ∧ psiR R (Vf x) ≤ 2 * R := by
  refine ⟨psiR_nonneg (Vf_pos x).le, ?_⟩
  rcases le_total (Vf x) (2 * R) with h | h
  · exact (psiR_le (Vf_pos x).le).trans h
  · rw [psiR_const hR h]; exact psiR_le (by linarith)

section super

variable (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))

lemma meas_section {F : ℝ × Ω → ℝ} (hF : Measurable F) (w : Ω) :
    Measurable (fun u : ℝ => F (u, w)) :=
  hF.comp (measurable_id'.prodMk measurable_const)

/-- generator inequality integrated along the path, weighted by a nonnegative `H` -/
lemma super_A1 (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {G : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hGm : Measurable G) {MG : ℝ}
    {s t' : ℝ≥0} (hst' : s ≤ t') (hGb : ∀ u : ℝ≥0, u ≤ t' → ∀ x, |G (u, x)| ≤ MG)
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hLm : Measurable L) {BL : ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : ∀ x, L x ≤ BL) {C : ℝ} (hC0 : 0 ≤ C)
    (hgen : ∀ (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), G (u, x) ≤ C * L x)
    {Hf : Ω → ℝ} (hHm : Measurable Hf) (hH0 : ∀ w, 0 ≤ Hf w) {BH : ℝ} (hHb : ∀ w, |Hf w| ≤ BH) :
    ∫ w, PI G X s t' w * Hf w ∂P ≤
      ∫ w, (∫ u in (s : ℝ)..(t' : ℝ), C * L (X u.toNNReal w)) * Hf w ∂P := by
  have hst'R : (s : ℝ) ≤ t' := by exact_mod_cast hst'
  have hpath1 : Measurable (fun p : ℝ × Ω => G (p.1.toNNReal, X p.1.toNNReal p.2)) :=
    measurable_path hXm hGm
  have hpath2 : Measurable (fun p : ℝ × Ω => C * L (X p.1.toNNReal p.2)) :=
    measurable_const.mul (measurable_path hXm (φ := fun z => L z.2) (hLm.comp measurable_snd))
  have hLabs : ∀ x, |C * L x| ≤ C * BL := fun x => by
    rw [abs_mul, abs_of_nonneg hC0, abs_of_nonneg (hL0 x)]
    exact mul_le_mul_of_nonneg_left (hLb x) hC0
  have hmono : ∀ w, PI G X s t' w * Hf w ≤
      (∫ u in (s : ℝ)..(t' : ℝ), C * L (X u.toNNReal w)) * Hf w := by
    intro w
    refine mul_le_mul_of_nonneg_right ?_ (hH0 w)
    unfold PI
    apply intervalIntegral.integral_mono_on hst'R
    · exact ii_of_meas_bound hst'R (meas_section hpath1 w) (C := MG)
        fun u hu => hGb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2) _
    · exact ii_of_meas_bound hst'R (meas_section hpath2 w) (C := C * BL) fun u _ => hLabs _
    · intro u _; exact hgen _ _
  have hint2 : Integrable (fun w => (∫ u in (s : ℝ)..(t' : ℝ), C * L (X u.toNNReal w)) *
      Hf w) P := by
    refine Integrable.of_bound ((measurable_iint hpath2 _ _).mul hHm).aestronglyMeasurable
      (C * BL * |(t' : ℝ) - s| * BH) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hHb w) (abs_nonneg _) (by
      have := (abs_nonneg _).trans (hLabs 0); positivity)
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
      (Real.norm_eq_abs _).symm ▸ hLabs _
  have hPIint : Integrable (fun w => PI G X s t' w * Hf w) P := by
    refine Integrable.of_bound ((measurable_PI hXm hGm s t').mul hHm).aestronglyMeasurable
      (MG * (t' - s) * BH) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_PI_le G X hGb hst' le_rfl w)
      (hHb w) (abs_nonneg _) (le_trans (abs_nonneg _) (abs_PI_le G X hGb hst' le_rfl w))
  exact integral_mono hPIint hint2 hmono

/-- Fubini and change of variables for the weighted Lyapunov integral. -/
lemma super_A2 (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hLm : Measurable L) {BL : ℝ} (hLb : ∀ x, |L x| ≤ BL)
    (C : ℝ) {Hf : Ω → ℝ} (hHm : Measurable Hf) {BH : ℝ} (hHb : ∀ w, |Hf w| ≤ BH)
    (s : ℝ≥0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ w, (∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ), C * L (X u.toNNReal w)) * Hf w ∂P =
      C * ∫ τ in Set.Ioc (0 : ℝ) σ, (∫ w, L (X (s + τ.toNNReal) w) * Hf w ∂P) := by
  have hpath2 : Measurable (fun p : ℝ × Ω => L (X p.1.toNNReal p.2)) :=
    measurable_path hXm (φ := fun z => L z.2) (hLm.comp measurable_snd)
  have e2 : (fun w => (∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ), C * L (X u.toNNReal w)) *
      Hf w) = fun w => ∫ u in (s : ℝ)..((s + σ.toNNReal : ℝ≥0) : ℝ),
        C * (L (X u.toNNReal w) * Hf w) := by
    funext w; rw [← intervalIntegral.integral_mul_const]; congr 1; funext u; ring
  have hle : (s : ℝ) ≤ ((s + σ.toNNReal : ℝ≥0) : ℝ) := by
    exact_mod_cast le_add_of_nonneg_right zero_le
  rw [e2, fubini_eq P (h := fun u w => C * (L (X u.toNNReal w) * Hf w))
    (measurable_const.mul (hpath2.mul (hHm.comp measurable_snd))) (C0 := |C| * (BL * BH))
    (fun u w => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hLb _) (hHb w) (abs_nonneg _)
        ((abs_nonneg _).trans (hLb 0))) (abs_nonneg _)) hle]
  simp_rw [integral_const_mul]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have ht'' : ((s + σ.toNNReal : ℝ≥0) : ℝ) = s + σ := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hσ]
  rw [ht'']
  have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := σ)
    (fun u : ℝ => ∫ w, L (X u.toNNReal w) * Hf w ∂P) (s : ℝ)
  rw [add_zero] at this
  rw [← this, intervalIntegral.integral_of_le hσ]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  rw [Real.toNNReal_add s.coe_nonneg hτ.1.le, Real.toNNReal_coe]

lemma super_gronwall (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hLm : Measurable L) {BL : ℝ} (hLb : ∀ x, |L x| ≤ BL)
    {C : ℝ} (hC0 : 0 ≤ C)
    {Hf : Ω → ℝ} (hHm : Measurable Hf) {BH : ℝ} (hHb : ∀ w, |Hf w| ≤ BH)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstep : ∀ t' : ℝ≥0, s ≤ t' →
      ∫ w, L (X t' w) * Hf w ∂P - ∫ w, L (X s w) * Hf w ∂P ≤
        ∫ w, (∫ u in (s : ℝ)..(t' : ℝ), C * L (X u.toNNReal w)) * Hf w ∂P) :
    ∫ w, L (X t w) * Hf w ∂P ≤ (∫ w, L (X s w) * Hf w ∂P) * Real.exp (C * ((t : ℝ) - s)) := by
  let φ : ℝ → ℝ := fun σ => ∫ w, L (X (s + σ.toNNReal) w) * Hf w ∂P
  have hjoint : Measurable (fun p : ℝ × Ω => L (X (s + p.1.toNNReal) p.2) * Hf p.2) := by
    have : Measurable (fun p : ℝ × Ω => X (s + p.1.toNNReal) p.2) :=
      hXm.comp ((measurable_const.add (measurable_real_toNNReal.comp measurable_fst)).prodMk
        measurable_snd)
    exact (hLm.comp this).mul (hHm.comp measurable_snd)
  have hφm : Measurable φ := (hjoint.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hbd : ∀ (u : ℝ≥0) (w : Ω), |L (X u w) * Hf w| ≤ BL * BH := fun u w => by
    rw [abs_mul]; exact mul_le_mul (hLb _) (hHb w) (abs_nonneg _) ((abs_nonneg _).trans (hLb 0))
  have hφb : ∀ σ, |φ σ| ≤ BL * BH := fun σ => abs_integral_le_of_abs_le P fun w => hbd _ w
  have key : ∀ σ ∈ Set.Icc (0 : ℝ) ((t : ℝ) - s),
      φ σ ≤ φ 0 + C * ∫ τ in Set.Ioc (0 : ℝ) σ, φ τ := by
    intro σ hσ
    have h1 := hstep (s + σ.toNNReal) (le_add_of_nonneg_right zero_le)
    rw [super_A2 X hXm P hLm hLb C hHm hHb s hσ.1] at h1
    have hφ0 : φ 0 = ∫ w, L (X s w) * Hf w ∂P := by
      simp only [φ, Real.toNNReal_zero, add_zero]
    rw [hφ0]
    exact by linarith
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
  have hg := FunctionalInequalities.Analysis.le_mul_exp_of_le_add_integral_readable hC0 hφm
    ⟨BL * BH, fun σ _ => hφb σ⟩ key ((t : ℝ) - s) ⟨hT, le_rfl⟩
  have e3 : s + ((t : ℝ) - s).toNNReal = t := by
    rw [← NNReal.coe_sub (by exact_mod_cast hst), Real.toNNReal_coe, add_tsub_cancel_of_le hst]
  simp only [φ, e3, Real.toNNReal_zero, add_zero] at hg
  exact hg

end super

/-- Supermartingale-type inequality for the truncated Lyapunov function. -/
lemma super_step
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) {R : ℝ} (hR : 0 < R)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (h : Fin n → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (hh : ∀ i x, 0 ≤ h i x) :
    ∫ w, psiR R (Vf (X t w)) * ∏ i, h i (X (r i) w) ∂P ≤
      (∫ w, psiR R (Vf (X s w)) * ∏ i, h i (X (r i) w) ∂P) *
        Real.exp ((d + 2) * K * ((t : ℝ) - s)) := by
  have hψVm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => psiR R (Vf x)) :=
    (psiR_contDiff.continuous.comp Vf_contDiff.continuous).measurable
  have hLb : ∀ x : EuclideanSpace ℝ (Fin d), |psiR R (Vf x)| ≤ 2 * R := fun x => by
    rw [abs_of_nonneg (psiV_bound hR x).1]; exact (psiV_bound hR x).2
  have hC0 : (0 : ℝ) ≤ (d + 2) * K := by positivity
  refine super_gronwall X hX.1 P hψVm hLb hC0 (measurable_hist hX.1 r h) (abs_hist_le X r h) hst ?_
  intro t' hst'
  have hsplit := mart_split_hist a b ha hb hlocal μ P X hX lyapF_contDiff
    (lyapF_hasCompactSupport hR) hst' r (fun i => (hr i)) h
  have iA : ∀ u : ℝ≥0, Integrable (fun w => psiR R (Vf (X u w)) * ∏ i, h i (X (r i) w)) P :=
    fun u => Integrable.of_bound ((hψVm.comp (measurable_eval' hX.1 u)).mul
      (measurable_hist hX.1 r h)).aestronglyMeasurable (2 * R * ∏ i, ‖h i‖)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hLb _) (abs_hist_le X r h w) (abs_nonneg _) (by linarith))
  have e1 : ∫ w, (lyapF R (X t' w) - lyapF R (X s w)) * ∏ i, h i (X (r i) w) ∂P =
      ∫ w, psiR R (Vf (X t' w)) * ∏ i, h i (X (r i) w) ∂P -
        ∫ w, psiR R (Vf (X s w)) * ∏ i, h i (X (r i) w) ∂P := by
    rw [← integral_sub (iA t') (iA s)]; congr 1; funext w; unfold lyapF; ring
  rw [← e1, hsplit]
  obtain ⟨MG, -, hMG⟩ := exists_gen_bound a b hlocal lyapF_contDiff (lyapF_hasCompactSupport hR) t'
  exact super_A1 X hX.1 P (measurable_gen a b ha hb lyapF_contDiff).1 hst'
    (fun u hu x => (hMG u hu x).1) hψVm (fun x => (psiV_bound hR x).1)
    (fun x => (psiV_bound hR x).2) hC0
    (fun u x => gen_lyapF_le hR (fun y => a (u, y)) (fun y => b (u, y)) (fun y v => hnonneg _ v) hK
      (fun y => hgr u y) x)
    (measurable_hist hX.1 r h) (fun w => Finset.prod_nonneg fun i _ => hh i _) (abs_hist_le X r h)

end EthierKurtz.C1


-- ===== C1Max =====

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Increasing continuous approximation of the indicator of an open set. -/
lemma open_approx {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    ∃ g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  have hF : IsClosed Uᶜ := hU.isClosed_compl
  let g : ℕ → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => 1 - (hF.apprSeq n x : ℝ), by fun_prop⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h2 := HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        have h1' : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
        have h2' : ((hF.apprSeq n y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h2
        have h3 := (hF.apprSeq n x).2
        have h4 := (hF.apprSeq n y).2
        rw [abs_le]; constructor <;> linarith)
  refine ⟨g, fun n x => ?_, fun x => ?_⟩
  · have h1 : ((hF.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h3 := (hF.apprSeq n x).2
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    constructor <;> linarith
  · have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) x
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have := ht'.const_sub (1 : ℝ)
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    have heq : U.indicator 1 x = 1 - ((Uᶜ.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
      by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
    rw [heq]
    exact this


/-- open-set history weight -/
noncomputable def OW (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (w : Ω) : ℝ :=
  h0 (X 0 w) * ∏ j, (U j).indicator 1 (X (r j) w)

lemma OW_nonneg (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ}
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (w : Ω) : 0 ≤ OW X h0 r U w :=
  mul_nonneg (hh0 _) (Finset.prod_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma OW_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ}
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (w : Ω) : OW X h0 r U w ≤ ‖h0‖ := by
  unfold OW
  have h1 : ∏ j, (U j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (X (r j) w) ≤ 1 :=
    Finset.prod_le_one (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
  have h2 : h0 (X 0 w) ≤ ‖h0‖ := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ h0.norm_coe_le_norm _)
  calc _ ≤ h0 (X 0 w) * 1 := mul_le_mul_of_nonneg_left h1 (hh0 _)
    _ ≤ ‖h0‖ := by rw [mul_one]; exact h2

lemma measurable_OW {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    {m : ℕ} (r : Fin m → ℝ≥0) {U : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, IsOpen (U j)) : Measurable (OW X h0 r U) := by
  unfold OW
  exact (h0.continuous.measurable.comp (measurable_eval' hXm 0)).mul
    (Finset.measurable_prod _ fun j _ => (measurable_const.indicator (hU j).measurableSet).comp
      (measurable_eval' hXm (r j)))

/-- The supermartingale inequality with open-set histories. -/
lemma super_open
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) {R : ℝ} (hR : 0 < R)
    {s t : ℝ≥0} (hst : s ≤ t) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (hh0 : ∀ x, 0 ≤ h0 x)
    {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s) (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (hU : ∀ j, IsOpen (U j)) :
    ∫ w, psiR R (Vf (X t w)) * OW X h0 r U w ∂P ≤
      (∫ w, psiR R (Vf (X s w)) * OW X h0 r U w ∂P) * Real.exp ((d + 2) * K * ((t : ℝ) - s)) := by
  choose g hg01 hgt using fun j => open_approx (hU j)
  have hψVm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => psiR R (Vf x)) :=
    (psiR_contDiff.continuous.comp Vf_contDiff.continuous).measurable
  have hLb : ∀ x : EuclideanSpace ℝ (Fin d), |psiR R (Vf x)| ≤ 2 * R := fun x => by
    rw [abs_of_nonneg (psiV_bound hR x).1]; exact (psiV_bound hR x).2
  -- approximating weights
  let Wk : ℕ → Ω → ℝ := fun k w => h0 (X 0 w) * ∏ j, g j k (X (r j) w)
  have hstepk : ∀ k, ∫ w, psiR R (Vf (X t w)) * Wk k w ∂P ≤
      (∫ w, psiR R (Vf (X s w)) * Wk k w ∂P) * Real.exp ((d + 2) * K * ((t : ℝ) - s)) := by
    intro k
    have := super_step a b ha hb hnonneg hlocal hK hgr μ P X hX hR hst
      (Fin.cons 0 r : Fin (m + 1) → ℝ≥0) (fun i => Fin.cases zero_le (fun j => hr j) i)
      (Fin.cons h0 (fun j => g j k)) (fun i x => Fin.cases (hh0 x) (fun j => (hg01 j k x).1) i)
    simpa [Fin.prod_univ_succ, Wk] using this
  have hWkb : ∀ k w, |Wk k w| ≤ ‖h0‖ := by
    intro k w
    simp only [Wk, abs_mul]
    have h1 : |∏ j, g j k (X (r j) w)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (hg01 j k _).1]; exact (hg01 j k _).2
    calc _ ≤ ‖h0‖ * 1 := mul_le_mul ((Real.norm_eq_abs _) ▸ h0.norm_coe_le_norm _) h1
          (abs_nonneg _) (norm_nonneg _)
      _ = ‖h0‖ := mul_one _
  have hWkm : ∀ k, Measurable (Wk k) := fun k =>
    (h0.continuous.measurable.comp (measurable_eval' hX.1 0)).mul
      (Finset.measurable_prod _ fun j _ => (g j k).continuous.measurable.comp
        (measurable_eval' hX.1 (r j)))
  have hWkt : ∀ w, Tendsto (fun k => Wk k w) atTop (𝓝 (OW X h0 r U w)) := by
    intro w
    unfold OW
    exact (tendsto_finset_prod _ fun j _ => hgt j (X (r j) w)).const_mul _
  have hlim : ∀ u : ℝ≥0, Tendsto (fun k => ∫ w, psiR R (Vf (X u w)) * Wk k w ∂P) atTop
      (𝓝 (∫ w, psiR R (Vf (X u w)) * OW X h0 r U w ∂P)) := by
    intro u
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * R * ‖h0‖)
      (fun k => ((hψVm.comp (measurable_eval' hX.1 u)).mul (hWkm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hLb _) (hWkb k w) (abs_nonneg _) (by linarith)
    · exact (hWkt w).const_mul _
  exact le_of_tendsto_of_tendsto' (hlim t) ((hlim s).mul_const _) hstepk


/-- discounted Lyapunov value -/
noncomputable def Wt (C R : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(C * t)) * psiR R (Vf x)

lemma Wt_nonneg {C R : ℝ} (hR : 0 < R) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Wt C R t x := mul_nonneg (Real.exp_pos _).le (psiV_bound hR x).1

lemma Wt_le {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Wt C R t x ≤ 2 * R := by
  unfold Wt
  have h1 : Real.exp (-(C * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ C * (t : ℝ) := mul_nonneg hC t.2; linarith)
  calc _ ≤ 1 * (2 * R) := mul_le_mul h1 (psiV_bound hR x).2 (psiV_bound hR x).1 zero_le_one
    _ = 2 * R := one_mul _

lemma Wt_continuous (C R : ℝ) (t : ℝ≥0) : Continuous (Wt (d := d) C R t) :=
  continuous_const.mul (psiR_contDiff.continuous.comp Vf_contDiff.continuous)

lemma intb (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ w, |g w| ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ hC w)

lemma measurableSet_exists_le_of_fin {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {C R lam : ℝ} {n : ℕ}
    (τ : Fin n → ℝ≥0) :
    MeasurableSet {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} := by
  have : {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} =
      ⋃ k, {w | lam ≤ Wt C R (τ k) (X (τ k) w)} := by ext w; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
    ((Wt_continuous _ _ _).measurable.comp (measurable_eval' hXm _))

section maximal

variable
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) {R : ℝ} (hR : 0 < R)

include ha hb hnonneg hlocal hK hgr hX hR in
/-- discounted supermartingale inequality with open-set histories -/
lemma super_W {s t : ℝ≥0} (hst : s ≤ t) (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (hh0 : ∀ x, 0 ≤ h0 x) {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hU : ∀ j, IsOpen (U j)) :
    ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R t (X t w) ∂P ≤
      ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R s (X s w) ∂P := by
  have h := super_open a b ha hb hnonneg hlocal hK hgr μ P X hX hR hst h0 hh0 r hr U hU
  set C := ((d : ℝ) + 2) * K
  have e1 : ∀ u : ℝ≥0, ∫ w, OW X h0 r U w * Wt C R u (X u w) ∂P =
      Real.exp (-(C * u)) * ∫ w, psiR R (Vf (X u w)) * OW X h0 r U w ∂P := by
    intro u
    rw [← integral_const_mul]; congr 1; funext w; unfold Wt; ring
  rw [e1, e1]
  have hexp : Real.exp (-(C * t)) * Real.exp (C * ((t : ℝ) - s)) = Real.exp (-(C * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (-(C * t)) * ((∫ w, psiR R (Vf (X s w)) * OW X h0 r U w ∂P) *
        Real.exp (C * ((t : ℝ) - s))) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [mul_comm (∫ w, _ ∂P), ← mul_assoc, hexp]

include ha hb hnonneg hlocal hK hgr hX hR in
/-- Discrete maximal inequality for the discounted Lyapunov process. -/
lemma maximal_ineq (n : ℕ) :
    ∀ (τ : Fin (n + 1) → ℝ≥0), Monotone τ →
    ∀ (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ x, 0 ≤ h0 x) →
    ∀ {m : ℕ} (r : Fin m → ℝ≥0), (∀ j, r j ≤ τ 0) →
    ∀ (U : Fin m → Set (EuclideanSpace ℝ (Fin d))), (∀ j, IsOpen (U j)) →
    ∀ {lam : ℝ}, 0 < lam →
      lam * ∫ w, OW X h0 r U w *
          {w | ∃ k, lam ≤ Wt ((d + 2) * K) R (τ k) (X (τ k) w)}.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r U w * Wt ((d + 2) * K) R (τ 0) (X (τ 0) w) ∂P := by
  have hC0 : (0 : ℝ) ≤ (d + 2) * K := by positivity
  have hXm := hX.1
  -- generic integrability
  have hOWb : ∀ {m : ℕ} (h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ x, 0 ≤ h0 x) →
      ∀ (r : Fin m → ℝ≥0) (U : Fin m → Set (EuclideanSpace ℝ (Fin d))) (w : Ω),
      |OW X h0 r U w| ≤ ‖h0‖ := fun h0 hh0 r U w => by
    rw [abs_of_nonneg (OW_nonneg X hh0 r U w)]; exact OW_le X hh0 r U w
  have hWm : ∀ u : ℝ≥0, Measurable (fun w => Wt ((d + 2) * K) R u (X u w)) := fun u =>
    (Wt_continuous _ _ u).measurable.comp (measurable_eval' hXm u)
  have hWb : ∀ (u : ℝ≥0) (w : Ω), |Wt ((d + 2) * K) R u (X u w)| ≤ 2 * R := fun u w => by
    rw [abs_of_nonneg (Wt_nonneg hR _ _)]; exact Wt_le hC0 hR _ _
  induction n with
  | zero =>
    intro τ _ h0 hh0 m r hr U hU lam hlam
    rw [← integral_const_mul]
    apply integral_mono
    · refine intb P (measurable_const.mul ((measurable_OW hXm h0 r hU).mul ?_))
        (C := lam * ‖h0‖) fun w => ?_
      · exact measurable_const.indicator (measurableSet_exists_le_of_fin hXm τ)
      · rw [abs_mul, abs_mul, abs_of_pos hlam]
        refine mul_le_mul_of_nonneg_left ?_ hlam.le
        calc _ ≤ ‖h0‖ * 1 := mul_le_mul (hOWb h0 hh0 r U w) (by
              unfold Set.indicator; split_ifs <;> simp) (abs_nonneg _) (norm_nonneg _)
          _ = ‖h0‖ := mul_one _
    · exact intb P ((measurable_OW hXm h0 r hU).mul (hWm _)) (C := ‖h0‖ * (2 * R)) fun w => by
        rw [abs_mul]; exact mul_le_mul (hOWb h0 hh0 r U w) (hWb _ w) (abs_nonneg _) (norm_nonneg _)
    · intro w
      beta_reduce
      by_cases hw : w ∈ {w | ∃ k, lam ≤ Wt ((d + 2) * K) R (τ k) (X (τ k) w)}
      · rw [Set.indicator_of_mem hw]
        obtain ⟨k, hk⟩ := hw
        have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
        subst hk0
        simp only [Pi.one_apply, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hk (OW_nonneg X hh0 r U w)
      · rw [Set.indicator_of_notMem hw]
        simp only [mul_zero]
        exact mul_nonneg (OW_nonneg X hh0 r U w) (Wt_nonneg hR _ _)
  | succ n ih =>
    intro τ hτ h0 hh0 m r hr U hU lam hlam
    set C := ((d : ℝ) + 2) * K with hCdef
    let B : Set Ω := {w | lam ≤ Wt C R (τ 0) (X (τ 0) w)}
    let U' : Set (EuclideanSpace ℝ (Fin d)) := {x | Wt C R (τ 0) x < lam}
    have hU' : IsOpen U' := isOpen_lt (Wt_continuous _ _ _) continuous_const
    have hBm : MeasurableSet B := measurableSet_le measurable_const (hWm _)
    let r' : Fin (m + 1) → ℝ≥0 := Fin.snoc r (τ 0)
    let Us : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d)) := Fin.snoc U U'
    have hUs : ∀ j, IsOpen (Us j) := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Us, Fin.snoc_last]; exact hU'
      · simp only [Us, Fin.snoc_castSucc]; exact hU i
    have hOW' : ∀ w, OW X h0 r' Us w = OW X h0 r U w * Bᶜ.indicator 1 w := by
      intro w
      unfold OW
      rw [Fin.prod_univ_castSucc]
      simp only [r', Us, Fin.snoc_castSucc, Fin.snoc_last]
      have : U'.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (X (τ 0) w) = Bᶜ.indicator 1 w := by
        by_cases hw : w ∈ B
        · have : X (τ 0) w ∉ U' := by
            intro h
            have h' : Wt C R (τ 0) (X (τ 0) w) < lam := h
            have hw' : lam ≤ Wt C R (τ 0) (X (τ 0) w) := hw
            linarith
          rw [Set.indicator_of_notMem this, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw)]
        · have : X (τ 0) w ∈ U' := by
            have hw' : ¬ lam ≤ Wt C R (τ 0) (X (τ 0) w) := hw
            exact not_le.mp hw'
          rw [Set.indicator_of_mem this, Set.indicator_of_mem (Set.mem_compl hw)]
          rfl
      rw [this]; ring
    have hτ01 : τ 0 ≤ τ 1 := hτ (Fin.zero_le _)
    have hr' : ∀ j, r' j ≤ Fin.tail τ 0 := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [r', Fin.snoc_last, Fin.tail]; exact hτ01
      · simp only [r', Fin.snoc_castSucc, Fin.tail]; exact (hr i).trans hτ01
    have hr'0 : ∀ j, r' j ≤ τ 0 := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [r', Fin.snoc_last]; exact le_rfl
      · simp only [r', Fin.snoc_castSucc]; exact hr i
    have hih := ih (Fin.tail τ) (fun i j hij => hτ (Fin.succ_le_succ_iff.mpr hij)) h0 hh0 r' hr' Us
      hUs hlam
    have hsup := super_W a b ha hb hnonneg hlocal hK hgr μ P X hX hR hτ01 h0 hh0 r' hr'0 Us hUs
    -- the events
    set E : Set Ω := {w | ∃ k, lam ≤ Wt C R (τ k) (X (τ k) w)} with hE
    set E' : Set Ω := {w | ∃ k, lam ≤ Wt C R (Fin.tail τ k) (X (Fin.tail τ k) w)} with hE'
    have hEm : MeasurableSet E := measurableSet_exists_le_of_fin hXm τ
    have hE'm : MeasurableSet E' := measurableSet_exists_le_of_fin hXm (Fin.tail τ)
    have hpt : ∀ w, OW X h0 r U w * E.indicator 1 w ≤
        OW X h0 r U w * B.indicator 1 w + OW X h0 r' Us w * E'.indicator 1 w := by
      intro w
      rw [hOW']
      by_cases hwB : w ∈ B
      · have hwE : w ∈ E := ⟨0, hwB⟩
        rw [Set.indicator_of_mem hwE, Set.indicator_of_mem hwB,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hwB)]
        simp
      · rw [Set.indicator_of_notMem hwB, Set.indicator_of_mem (Set.mem_compl hwB)]
        simp only [Pi.one_apply, mul_zero, zero_add, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (OW_nonneg X hh0 r U w)
        by_cases hwE : w ∈ E
        · rw [Set.indicator_of_mem hwE]
          obtain ⟨k, hk⟩ := hwE
          refine Fin.cases (fun hk => absurd hk hwB) (fun k' hk => ?_) k hk
          rw [Set.indicator_of_mem (show w ∈ E' from ⟨k', hk⟩)]
        · rw [Set.indicator_of_notMem hwE]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    -- integrability
    have hind : ∀ (S : Set Ω) (w : Ω), |S.indicator (1 : Ω → ℝ) w| ≤ 1 := fun S w => by
      unfold Set.indicator; split_ifs <;> simp
    have iOWind : ∀ {m : ℕ} (rr : Fin m → ℝ≥0) (UU : Fin m → Set (EuclideanSpace ℝ (Fin d))),
        (∀ j, IsOpen (UU j)) → ∀ (S : Set Ω), MeasurableSet S →
        Integrable (fun w => OW X h0 rr UU w * S.indicator 1 w) P := fun rr UU hUU S hS =>
      intb P ((measurable_OW hXm h0 rr hUU).mul (measurable_const.indicator hS))
        (C := ‖h0‖ * 1) fun w => by
          rw [abs_mul]; exact mul_le_mul (hOWb h0 hh0 rr UU w) (hind S w) (abs_nonneg _)
            (norm_nonneg _)
    have iOWW : ∀ {m : ℕ} (rr : Fin m → ℝ≥0) (UU : Fin m → Set (EuclideanSpace ℝ (Fin d))),
        (∀ j, IsOpen (UU j)) → ∀ (S : Set Ω), MeasurableSet S →
        Integrable (fun w => OW X h0 rr UU w * S.indicator 1 w * Wt C R (τ 0) (X (τ 0) w)) P :=
      fun rr UU hUU S hS => intb P (((measurable_OW hXm h0 rr hUU).mul
        (measurable_const.indicator hS)).mul (hWm _)) (C := ‖h0‖ * 1 * (2 * R)) fun w => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hOWb h0 hh0 rr UU w) (hind S w) (abs_nonneg _)
            (norm_nonneg _)) (hWb _ w) (abs_nonneg _) (by positivity)
    have step1 : lam * ∫ w, OW X h0 r U w * E.indicator 1 w ∂P ≤
        lam * ∫ w, OW X h0 r U w * B.indicator 1 w ∂P +
          lam * ∫ w, OW X h0 r' Us w * E'.indicator 1 w ∂P := by
      rw [← mul_add, ← integral_add (iOWind r U hU B hBm) (iOWind r' Us hUs E' hE'm)]
      exact mul_le_mul_of_nonneg_left (integral_mono (iOWind r U hU E hEm)
        ((iOWind r U hU B hBm).add (iOWind r' Us hUs E' hE'm)) hpt) hlam.le
    have step2 : lam * ∫ w, OW X h0 r U w * B.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r U w * B.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((iOWind r U hU B hBm).const_mul _) (iOWW r U hU B hBm) fun w => ?_
      by_cases hwB : w ∈ B
      · rw [Set.indicator_of_mem hwB]
        simp only [Pi.one_apply, mul_one]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hwB (OW_nonneg X hh0 r U w)
      · rw [Set.indicator_of_notMem hwB]; simp
    have step3 : ∫ w, OW X h0 r' Us w * Wt C R (τ 0) (X (τ 0) w) ∂P =
        ∫ w, OW X h0 r U w * Bᶜ.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      congr 1; funext w; rw [hOW']
    have step4 : ∫ w, OW X h0 r U w * B.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P +
        ∫ w, OW X h0 r U w * Bᶜ.indicator 1 w * Wt C R (τ 0) (X (τ 0) w) ∂P =
        ∫ w, OW X h0 r U w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      rw [← integral_add (iOWW r U hU B hBm) (iOWW r U hU Bᶜ hBm.compl)]
      congr 1; funext w
      by_cases hwB : w ∈ B
      · rw [Set.indicator_of_mem hwB, Set.indicator_of_notMem (show w ∉ Bᶜ from fun h => h hwB)]
        simp
      · rw [Set.indicator_of_notMem hwB, Set.indicator_of_mem (Set.mem_compl hwB)]
        simp
    have hih' : lam * ∫ w, OW X h0 r' Us w * E'.indicator 1 w ∂P ≤
        ∫ w, OW X h0 r' Us w * Wt C R (τ 0) (X (τ 0) w) ∂P := by
      refine hih.trans ?_
      have := hsup
      simpa [Fin.tail] using this
    linarith

end maximal

end EthierKurtz.C1


-- ===== C1NE =====

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- continuous cutoff: `1` on the closed ball of radius `ρ`, `0` outside the ball of radius `ρ+1` -/
noncomputable def cutoff (ρ : ℝ) : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 (ρ + 1 - ‖x‖)), by fun_prop⟩ 1 (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ max 0 (min 1 (ρ + 1 - ‖x‖)) := le_max_left _ _
      have h2 : max 0 (min 1 (ρ + 1 - ‖x‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ max 0 (min 1 (ρ + 1 - ‖y‖)) := le_max_left _ _
      have h4 : max 0 (min 1 (ρ + 1 - ‖y‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith)

lemma cutoff_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoff ρ x = max 0 (min 1 (ρ + 1 - ‖x‖)) := rfl

lemma cutoff_nonneg (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cutoff ρ x := le_max_left _ _

lemma cutoff_le_one (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : cutoff ρ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_one {ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ρ) : cutoff ρ x = 1 := by
  rw [cutoff_apply, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutoff_mul_V_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoff ρ x * Vf x ≤ 1 + (ρ + 1) ^ 2 := by
  by_cases hx : ‖x‖ ≤ ρ + 1
  · have hV : Vf x ≤ 1 + (ρ + 1) ^ 2 := by
      unfold Vf; nlinarith [norm_nonneg x]
    calc cutoff ρ x * Vf x ≤ 1 * (1 + (ρ + 1) ^ 2) :=
          mul_le_mul (cutoff_le_one ρ x) hV (Vf_pos x).le zero_le_one
      _ = _ := one_mul _
  · have : cutoff ρ x = 0 := by
      rw [cutoff_apply, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    rw [this, zero_mul]; positivity


section ne

variable
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)

include ha hb hnonneg hlocal hK hgr hX in
/-- Maximal bound over a finite set of times. -/
lemma finite_bound (N : ℝ≥0) (S : Finset ℝ≥0) (hS : ∀ q ∈ S, q ≤ N) {ρ lam : ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    P.real {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} ≤
      Real.exp ((d + 2) * K * N) * (1 + (ρ + 1) ^ 2) / lam := by
  set C : ℝ := ((d : ℝ) + 2) * K with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hbound0 : 0 ≤ Real.exp (C * N) * (1 + (ρ + 1) ^ 2) / lam := by positivity
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have : {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} = ∅ := by
      ext w; simp [hSe]
    rw [this]; simpa using hbound0
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by
    have := Finset.card_pos.mpr hSne; omega⟩
  let τ : Fin (n + 1) → ℝ≥0 := S.orderEmbOfFin hn
  have hτm : Monotone τ := (S.orderEmbOfFin hn).monotone
  have hXm := hX.1
  set lam' : ℝ := Real.exp (-(C * N)) * lam with hlam'
  have hlam'0 : 0 < lam' := mul_pos (Real.exp_pos _) hlam
  let h0 : EuclideanSpace ℝ (Fin d) →ᵇ ℝ := cutoff ρ
  have hh0 : ∀ x, 0 ≤ h0 x := cutoff_nonneg ρ
  have hR : 0 < lam := hlam
  -- maximal inequality with R := lam
  have hmax := maximal_ineq a b ha hb hnonneg hlocal hK hgr μ P X hX hR n τ hτm h0 hh0
    (m := 0) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j) hlam'0
  have hsup := super_W a b ha hb hnonneg hlocal hK hgr μ P X hX hR (s := 0) (t := τ 0) zero_le
    h0 hh0 (m := 0) Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0 (fun j => Fin.elim0 j)
  have hOW : ∀ w, OW X h0 (Fin.elim0 : Fin 0 → ℝ≥0)
      (Fin.elim0 : Fin 0 → Set (EuclideanSpace ℝ (Fin d))) w = h0 (X 0 w) := fun w => by
    simp [OW]
  simp only [hOW] at hmax hsup
  -- bound at time 0
  have hWm : ∀ u : ℝ≥0, Measurable (fun w => Wt C lam u (X u w)) := fun u =>
    (Wt_continuous _ _ u).measurable.comp (measurable_eval' hXm u)
  have h0m : Measurable (fun w => h0 (X 0 w)) := h0.continuous.measurable.comp (measurable_eval' hXm 0)
  have h0bd : ∫ w, h0 (X 0 w) * Wt C lam 0 (X 0 w) ∂P ≤ 1 + (ρ + 1) ^ 2 := by
    have hpt : ∀ w, h0 (X 0 w) * Wt C lam 0 (X 0 w) ≤ 1 + (ρ + 1) ^ 2 := by
      intro w
      have hW : Wt C lam 0 (X 0 w) ≤ Vf (X 0 w) := by
        unfold Wt; simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
        exact psiR_le (Vf_pos _).le
      exact (mul_le_mul_of_nonneg_left hW (hh0 _)).trans (cutoff_mul_V_le hρ _)
    calc _ ≤ ∫ _w, (1 + (ρ + 1) ^ 2 : ℝ) ∂P := by
          apply integral_mono _ (integrable_const _) hpt
          refine intb P (h0m.mul (hWm 0)) (C := 1 * (2 * lam)) fun w => ?_
          rw [abs_mul, abs_of_nonneg (hh0 _), abs_of_nonneg (Wt_nonneg hR _ _)]
          exact mul_le_mul (cutoff_le_one ρ _) (Wt_le hC0 hR _ _) (Wt_nonneg hR _ _) zero_le_one
      _ = 1 + (ρ + 1) ^ 2 := by simp
  set E : Set Ω := {w | ∃ k, lam' ≤ Wt C lam (τ k) (X (τ k) w)} with hE
  have hEm : MeasurableSet E := measurableSet_exists_le_of_fin hXm τ
  set A : Set Ω := {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S, lam ≤ Vf (X q w)} with hA
  have hAE : ∀ w, A.indicator (1 : Ω → ℝ) w ≤ h0 (X 0 w) * E.indicator 1 w := by
    intro w
    by_cases hw : w ∈ A
    · obtain ⟨hw0, q, hqS, hq⟩ := hw
      have hq' : q ∈ Set.range τ := by
        rw [show Set.range τ = (S : Set ℝ≥0) from Finset.range_orderEmbOfFin S hn]; exact hqS
      obtain ⟨k, hk⟩ := hq'
      have hwE : w ∈ E := by
        refine ⟨k, ?_⟩
        rw [hk]
        unfold Wt
        have h1 : Real.exp (-(C * N)) ≤ Real.exp (-(C * q)) := Real.exp_le_exp.mpr (by
          have : (q : ℝ) ≤ N := by exact_mod_cast hS q hqS
          nlinarith)
        have h2 : lam ≤ psiR lam (Vf (X q w)) := by
          have := psiR_ge_min hR (Vf_pos (X q w)).le
          rw [min_eq_right hq] at this; exact this
        rw [hlam']
        exact mul_le_mul h1 h2 hlam.le (Real.exp_pos _).le
      rw [Set.indicator_of_mem (show w ∈ A from ⟨hw0, q, hqS, hq⟩), Set.indicator_of_mem hwE,
        cutoff_eq_one hw0]
      simp
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (hh0 _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hAm : MeasurableSet A := by
    have : A = {w | ‖X 0 w‖ ≤ ρ} ∩ ⋃ q ∈ S, {w | lam ≤ Vf (X q w)} := by
      ext w; simp [A]
    rw [this]
    refine (measurableSet_le (measurable_eval' hXm 0).norm measurable_const).inter
      (MeasurableSet.biUnion S.countable_toSet fun q _ => measurableSet_le measurable_const
        ((Vf_contDiff.continuous.measurable).comp (measurable_eval' hXm q)))
  have hPA : P.real A ≤ ∫ w, h0 (X 0 w) * E.indicator 1 w ∂P := by
    rw [← integral_indicator_one hAm]
    refine integral_mono (intb P (measurable_const.indicator hAm) (C := 1) fun w => by
        unfold Set.indicator; split_ifs <;> simp)
      (intb P (h0m.mul (measurable_const.indicator hEm)) (C := 1) fun w => by
        rw [abs_mul, abs_of_nonneg (hh0 _)]
        calc _ ≤ 1 * 1 := mul_le_mul (cutoff_le_one ρ _) (by unfold Set.indicator; split_ifs <;> simp)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _) hAE
  have hchain : lam' * P.real A ≤ 1 + (ρ + 1) ^ 2 :=
    (mul_le_mul_of_nonneg_left hPA hlam'0.le).trans (hmax.trans (hsup.trans (by
      simpa using h0bd)))
  rw [le_div_iff₀ hlam]
  have : Real.exp (-(C * N)) * Real.exp (C * N) = 1 := by rw [← Real.exp_add]; simp
  calc P.real A * lam = (Real.exp (-(C * N)) * Real.exp (C * N)) * (lam * P.real A) := by
        rw [this]; ring
    _ = Real.exp (C * N) * (lam' * P.real A) := by rw [hlam']; ring
    _ ≤ Real.exp (C * N) * (1 + (ρ + 1) ^ 2) := mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le

include ha hb hnonneg hlocal hK hgr hX in
/-- No explosion: the path is bounded on the rational times of `[0, N]`, almost surely. -/
lemma nonexplosion (N : ℝ≥0) :
    ∀ᵐ w ∂P, ∃ B : ℝ, ∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ N → ‖X q w‖ ≤ B := by
  have hXm := hX.1
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set c : ℕ → ℝ := fun ρ => Real.exp ((d + 2) * K * N) * (1 + ((ρ : ℝ) + 1) ^ 2) with hc
  -- the sets
  let A : ℕ → ℕ → Set Ω := fun ρ l => {w | ‖X 0 w‖ ≤ ρ ∧
    ∃ q : ℚ≥0, ((q : ℝ≥0)) ≤ N ∧ ((l : ℝ) + 1) ≤ Vf (X q w)}
  let S : ℕ → Finset ℝ≥0 := fun k => ((Finset.range k).image (fun i => ((e i : ℚ≥0) : ℝ≥0))).filter
    (fun t => t ≤ N)
  let Ak : ℕ → ℕ → ℕ → Set Ω := fun ρ l k => {w | ‖X 0 w‖ ≤ ρ ∧ ∃ q ∈ S k, ((l : ℝ) + 1) ≤ Vf (X q w)}
  have hAk_meas : ∀ ρ l k, MeasurableSet (Ak ρ l k) := by
    intro ρ l k
    have : Ak ρ l k = {w | ‖X 0 w‖ ≤ ρ} ∩ ⋃ q ∈ S k, {w | ((l : ℝ) + 1) ≤ Vf (X q w)} := by
      ext w; simp [Ak]
    rw [this]
    exact (measurableSet_le (measurable_eval' hXm 0).norm measurable_const).inter
      (MeasurableSet.biUnion (S k).countable_toSet fun q _ => measurableSet_le measurable_const
        ((Vf_contDiff.continuous.measurable).comp (measurable_eval' hXm q)))
  have hAk_mono : ∀ ρ l, Monotone (Ak ρ l) := by
    intro ρ l k k' hkk' w ⟨h1, q, hq, h2⟩
    refine ⟨h1, q, ?_, h2⟩
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hq ⊢
    obtain ⟨⟨i, hi, rfl⟩, hN⟩ := hq
    exact ⟨⟨i, lt_of_lt_of_le hi hkk', rfl⟩, hN⟩
  have hA_eq : ∀ ρ l, A ρ l = ⋃ k, Ak ρ l k := by
    intro ρ l
    ext w
    simp only [A, Ak, S, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨h1, q, hqN, h2⟩
      obtain ⟨i, rfl⟩ := he q
      exact ⟨i + 1, h1, _, ⟨⟨i, by omega, rfl⟩, hqN⟩, h2⟩
    · rintro ⟨k, h1, t, ⟨⟨i, _, rfl⟩, hN⟩, h2⟩
      exact ⟨h1, e i, hN, h2⟩
  have hA_bound : ∀ ρ l, P.real (A ρ l) ≤ c ρ / ((l : ℝ) + 1) := by
    intro ρ l
    have hk : ∀ k, P (Ak ρ l k) ≤ ENNReal.ofReal (c ρ / ((l : ℝ) + 1)) := by
      intro k
      have := finite_bound a b ha hb hnonneg hlocal hK hgr μ P X hX N (S k)
        (fun q hq => (Finset.mem_filter.mp hq).2) (ρ := ρ) (lam := (l : ℝ) + 1)
        (Nat.cast_nonneg _) (by positivity)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Ak ρ l k))]
      exact ENNReal.ofReal_le_ofReal this
    rw [hA_eq, measureReal_def, (hAk_mono ρ l).measure_iUnion]
    have : (⨆ k, P (Ak ρ l k)) ≤ ENNReal.ofReal (c ρ / ((l : ℝ) + 1)) := iSup_le hk
    calc (⨆ k, P (Ak ρ l k)).toReal ≤ (ENNReal.ofReal (c ρ / ((l : ℝ) + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = c ρ / ((l : ℝ) + 1) := ENNReal.toReal_ofReal (by positivity)
  have hnull : ∀ ρ, P (⋂ l, A ρ l) = 0 := by
    intro ρ
    have hle : ∀ l : ℕ, P.real (⋂ l, A ρ l) ≤ c ρ / ((l : ℝ) + 1) := fun l =>
      (measureReal_mono (Set.iInter_subset _ l)).trans (hA_bound ρ l)
    have hlim : Tendsto (fun l : ℕ => c ρ / ((l : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (c ρ)
      have h2 := this.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun l => ?_
      simp [Function.comp]
    have h0 : P.real (⋂ l, A ρ l) ≤ 0 := ge_of_tendsto' hlim hle
    have h0' : P.real (⋂ l, A ρ l) = 0 := le_antisymm h0 measureReal_nonneg
    rwa [measureReal_eq_zero_iff (measure_ne_top _ _)] at h0'
  have hbad : P (⋃ ρ, ⋂ l, A ρ l) = 0 := measure_iUnion_null hnull
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hbad
  simp only [Set.mem_setOf_eq, not_exists, not_forall, not_le] at hw
  simp only [Set.mem_iUnion, Set.mem_iInter]
  obtain ⟨ρ, hρ⟩ := exists_nat_ge ‖X 0 w‖
  refine ⟨ρ, fun l => ⟨hρ, ?_⟩⟩
  obtain ⟨q, hqN, hq⟩ := hw (Real.sqrt (l + 1))
  refine ⟨q, hqN, ?_⟩
  unfold Vf
  have h1 : ((l : ℝ) + 1) ≤ ‖X q w‖ ^ 2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ l + 1 by positivity)
    have hs0 := Real.sqrt_nonneg ((l:ℝ) + 1)
    nlinarith [mul_lt_mul'' hq hq hs0 hs0]
  linarith

end ne

end EthierKurtz.C1


-- ===== C1KC =====

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace EthierKurtz.C1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- clamp a real time into `[0, N]` -/
noncomputable def clampN (N : ℝ≥0) (τ : ℝ) : ℝ≥0 := min τ.toNNReal N

lemma dist_clampN_le (N : ℝ≥0) (s t : ℝ) :
    |((clampN N s : ℝ≥0) : ℝ) - (clampN N t : ℝ≥0)| ≤ |s - t| := by
  unfold clampN
  have h1 : |((s.toNNReal : ℝ≥0) : ℝ) - (t.toNNReal : ℝ≥0)| ≤ |s - t| := by
    simp only [Real.coe_toNNReal']
    exact abs_max_sub_max_le_abs s t 0
  have h2 : |((min s.toNNReal N : ℝ≥0) : ℝ) - (min t.toNNReal N : ℝ≥0)| ≤
      |((s.toNNReal : ℝ≥0) : ℝ) - (t.toNNReal : ℝ≥0)| := by
    simp only [NNReal.coe_min]
    exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  exact h2.trans h1

/-- Kolmogorov–Chentsov on a bounded time interval for a bounded real process with
fourth-moment increments `≤ C (t - s)^2`. -/
lemma kc_on_interval (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℝ)
    (hZm : ∀ t, Measurable (Z t)) {B : ℝ} (hZb : ∀ t v, |Z t v| ≤ B) (N : ℝ≥0) {C : ℝ}
    (hC : 0 ≤ C)
    (hmom : ∀ s t : ℝ≥0, s ≤ t → t ≤ N → ∫ v, (Z t v - Z s v) ^ 4 ∂P ≤ C * (t - s) ^ 2) :
    ∃ Y : ℝ → Ω → ℝ, (∀ᵐ v ∂P, Continuous (fun t => Y t v)) ∧
      ∀ t : ℝ≥0, t ≤ N → ∀ᵐ v ∂P, Y t v = Z t v := by
  let W : ℝ → Ω → ℝ := fun τ => Z (clampN N τ)
  have hmom' : ∀ s t : ℝ, ∫ v, (W t v - W s v) ^ 4 ∂P ≤ C * (t - s) ^ 2 := by
    intro s t
    rcases le_total (clampN N s) (clampN N t) with h | h
    · refine (hmom _ _ h (min_le_right _ _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← sq_abs, ← sq_abs (t - s)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := dist_clampN_le N t s
      exact this
    · have e : ∀ v, (W t v - W s v) ^ 4 = (Z (clampN N s) v - Z (clampN N t) v) ^ 4 := fun v => by
        simp only [W]; ring
      simp_rw [e]
      refine (hmom _ _ h (min_le_right _ _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← sq_abs, ← sq_abs (t - s)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := dist_clampN_le N s t
      rw [abs_sub_comm s t] at this
      exact this
  have hW : ProbabilityTheory.IsKolmogorovProcess W P 4 2 C.toNNReal := by
    refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
    · rw [← (BorelSpace.measurable_eq (α := ℝ × ℝ))]
      exact (hZm _).prodMk (hZm _)
    · have hint : Integrable (fun v => (W s v - W t v) ^ 4) P := by
        refine Integrable.of_bound (((hZm _).sub (hZm _)).pow_const 4).aestronglyMeasurable
          ((B + B) ^ 4) (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hZb _ _) (hZb _ _))) 4
      have e1 : ∀ v, edist (W s v) (W t v) ^ (4 : ℝ) = ENNReal.ofReal ((W s v - W t v) ^ 4) := by
        intro v
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
          abs_of_nonneg (by positivity)]
      simp_rw [e1]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by positivity)]
      have e2 : edist s t ^ (2 : ℝ) = ENNReal.ofReal ((t - s) ^ 2) := by
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, ← neg_sub,
          neg_sq]
      rw [e2]
      show _ ≤ ENNReal.ofReal C * _
      rw [← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      have := hmom' s t
      have e3 : ∀ v, (W s v - W t v) ^ 4 = (W t v - W s v) ^ 4 := fun v => by ring
      simp_rw [e3]
      simpa using this
  obtain ⟨Y, hYc, hYW⟩ :=
    LevyStochCalc.Brownian.Continuity.kolmogorovChentsov_modification P W hW (by norm_num)
  refine ⟨Y, hYc, fun t ht => ?_⟩
  filter_upwards [hYW t] with v hv
  rw [hv]
  simp only [W, clampN, Real.toNNReal_coe, min_eq_left ht]

end EthierKurtz.C1


-- ===== C1Main =====

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.C1

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- smooth bump: `1` on the closed ball of radius `R+1`, supported in the ball of radius `R+2` -/
noncomputable def bumpR (R : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨(R : ℝ) + 1, (R : ℝ) + 2, by positivity, by linarith⟩

/-- localized coordinate functions -/
noncomputable def fR (R : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bumpR R x * x i

lemma fR_contDiff (R : ℕ) (i : Fin d) : ContDiff ℝ ∞ (fR (d := d) R i) := by
  unfold fR
  exact (bumpR R).contDiff.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

lemma fR_hasCompactSupport (R : ℕ) (i : Fin d) : HasCompactSupport (fR (d := d) R i) :=
  (bumpR R).hasCompactSupport.mul_right

lemma fR_eq {R : ℕ} (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ (R : ℝ) + 1) :
    fR R i x = x i := by
  unfold fR
  rw [(bumpR R).one_of_mem_closedBall (by simpa [bumpR] using hx), one_mul]

/-- rational approximations from below -/
noncomputable def qseq (t : ℝ≥0) (n : ℕ) : ℚ≥0 := (⌊(t : ℝ) * (n + 1)⌋₊ : ℚ≥0) / (n + 1)

lemma qseq_coe (t : ℝ≥0) (n : ℕ) :
    (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) = (⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) := by
  simp [qseq]

lemma qseq_le (t : ℝ≥0) (n : ℕ) : ((qseq t n : ℚ≥0) : ℝ≥0) ≤ t := by
  rw [← NNReal.coe_le_coe, qseq_coe, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma qseq_tendsto (t : ℝ≥0) :
    Tendsto (fun n => (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hlow : ∀ n : ℕ, (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) := by
    intro n
    rw [qseq_coe, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    have := Nat.lt_floor_add_one ((t : ℝ) * (n + 1))
    linarith
  have hup : ∀ n : ℕ, (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) ≤ t := fun n => by
    exact_mod_cast qseq_le t n
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (t : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow hup

lemma qseq_tendsto' (t : ℝ≥0) :
    Tendsto (fun n => ((qseq t n : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]; exact qseq_tendsto t


lemma euclid_eq_symm (x : EuclideanSpace ℝ (Fin d)) :
    x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i) := by
  ext i; simp

/-- The continuous modification. -/
theorem exists_continuous_modification
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    {K : ℝ} (hK : 0 ≤ K)
    (hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ w, Continuous (fun t => Y t w)) ∧ (∀ t, Measurable (Y t)) ∧ ∀ t, Y t =ᵐ[P] X t := by
  have hXm := hX.1
  -- coordinatewise Kolmogorov–Chentsov versions
  have hkc : ∀ (R : ℕ) (i : Fin d) (N : ℕ), ∃ Yc : ℝ → Ω → ℝ,
      (∀ᵐ w ∂P, Continuous (fun t => Yc t w)) ∧
        ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) → ∀ᵐ w ∂P, Yc t w = fR R i (X t w) := by
    intro R i N
    obtain ⟨C, hC0, hC⟩ := fourth_moment a b ha hb hlocal μ P X hX (fR_contDiff R i)
      (fR_hasCompactSupport R i) (N : ℝ≥0)
    obtain ⟨B, -, hB⟩ := exists_abs_bound (fR_contDiff R i).continuous (fR_hasCompactSupport R i)
    exact kc_on_interval P (fun t w => fR R i (X t w))
      (fun t => (fR_contDiff R i).continuous.measurable.comp (measurable_eval' hXm t))
      (fun t w => hB _) (N : ℝ≥0) hC0 (fun s t hst htN => hC s t hst htN)
  choose Yc hYcc hYcX using hkc
  -- the good event
  have hgood : ∀ᵐ w ∂P, (∀ R i N, Continuous (fun t => Yc R i N t w)) ∧
      (∀ R i (N : ℕ) (q : ℚ≥0), ((q : ℝ≥0)) ≤ (N : ℝ≥0) → Yc R i N ((q : ℝ≥0) : ℝ) w = fR R i (X q w)) ∧
      (∀ N : ℕ, ∃ B : ℝ, ∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ (N : ℝ≥0) → ‖X q w‖ ≤ B) := by
    have g1 : ∀ᵐ w ∂P, ∀ (R : ℕ) (i : Fin d) (N : ℕ), Continuous (fun t => Yc R i N t w) :=
      ae_all_iff.mpr fun R => ae_all_iff.mpr fun i => ae_all_iff.mpr fun N => hYcc R i N
    have g2 : ∀ᵐ w ∂P, ∀ (R : ℕ) (i : Fin d) (N : ℕ) (q : ℚ≥0), ((q : ℝ≥0)) ≤ (N : ℝ≥0) →
        Yc R i N ((q : ℝ≥0) : ℝ) w = fR R i (X q w) := by
      refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun i => ae_all_iff.mpr fun N =>
        ae_all_iff.mpr fun q => ?_
      by_cases hq : ((q : ℝ≥0)) ≤ (N : ℝ≥0)
      · filter_upwards [hYcX R i N q hq] with w hw _ using hw
      · exact ae_of_all _ fun w h => absurd h hq
    have g3 : ∀ᵐ w ∂P, ∀ N : ℕ, ∃ B : ℝ, ∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ (N : ℝ≥0) → ‖X q w‖ ≤ B :=
      ae_all_iff.mpr fun N => nonexplosion a b ha hb hnonneg hlocal hK hgr μ P X hX (N : ℝ≥0)
    filter_upwards [g1, g2, g3] with w h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  set G : Set Ω := Tᶜ with hG
  have hGm : MeasurableSet G := hTm.compl
  have hGgood : ∀ w ∈ G, (∀ R i N, Continuous (fun t => Yc R i N t w)) ∧
      (∀ R i (N : ℕ) (q : ℚ≥0), ((q : ℝ≥0)) ≤ (N : ℝ≥0) → Yc R i N ((q : ℝ≥0) : ℝ) w = fR R i (X q w)) ∧
      (∀ N : ℕ, ∃ B : ℝ, ∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ (N : ℝ≥0) → ‖X q w‖ ≤ B) := by
    intro w hw
    by_contra h
    exact hw (hTsub h)
  -- the limit along rational times, on the good event
  have hlim : ∀ w ∈ G, ∀ (N : ℕ) (R : ℕ) (B : ℝ),
      (∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ (N : ℝ≥0) → ‖X q w‖ ≤ B) → B ≤ (R : ℝ) + 1 →
      ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) →
        Tendsto (fun n => X (qseq t n) w) atTop
          (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc R i N t w))) := by
    intro w hw N R B hB hBR t htN
    obtain ⟨hc, hq, -⟩ := hGgood w hw
    have heq : ∀ n, X (qseq t n) w =
        (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc R i N (((qseq t n : ℚ≥0) : ℝ≥0) : ℝ) w) := by
      intro n
      have hqN : ((qseq t n : ℚ≥0) : ℝ≥0) ≤ (N : ℝ≥0) := (qseq_le t n).trans htN
      conv_lhs => rw [euclid_eq_symm (X (qseq t n) w)]
      congr 1; funext i
      rw [hq R i N (qseq t n) hqN, fR_eq i ((hB _ hqN).trans hBR)]
    simp_rw [heq]
    refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp ?_
    exact tendsto_pi_nhds.mpr fun i => ((hc R i N).tendsto _).comp (qseq_tendsto t)
  -- definition of the modification
  classical
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t w =>
    if w ∈ G then limUnder atTop (fun n => X (qseq t n) w) else 0
  have hYval : ∀ w ∈ G, ∀ (N R : ℕ) (B : ℝ),
      (∀ q : ℚ≥0, ((q : ℝ≥0)) ≤ (N : ℝ≥0) → ‖X q w‖ ≤ B) → B ≤ (R : ℝ) + 1 →
      ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) →
        Y t w = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc R i N t w) := by
    intro w hw N R B hB hBR t htN
    simp only [Y, if_pos hw]
    exact (hlim w hw N R B hB hBR t htN).limUnder_eq
  have hYconv : ∀ w ∈ G, ∀ t, Tendsto (fun n => X (qseq t n) w) atTop (𝓝 (Y t w)) := by
    intro w hw t
    obtain ⟨-, -, hbd⟩ := hGgood w hw
    obtain ⟨B, hB⟩ := hbd ⌈(t : ℝ)⌉₊
    have htN : t ≤ ((⌈(t : ℝ)⌉₊ : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
    rw [hYval w hw _ ⌈B⌉₊ B hB (by linarith [Nat.le_ceil B]) t htN]
    exact hlim w hw _ ⌈B⌉₊ B hB (by linarith [Nat.le_ceil B]) t htN
  refine ⟨Y, ?_, ?_, ?_⟩
  · -- continuity
    intro w
    by_cases hw : w ∈ G
    · rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨-, -, hbd⟩ := hGgood w hw
      obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(t₀ : ℝ)⌉₊ + 1 := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ := hbd N
      have hev : ∀ᶠ t in 𝓝 t₀, Y t w =
          (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Yc ⌈B⌉₊ i N t w) := by
        have hlt : t₀ < (N : ℝ≥0) := by
          rw [← NNReal.coe_lt_coe, hN]; push_cast
          have := Nat.le_ceil (t₀ : ℝ); linarith
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact hYval w hw N ⌈B⌉₊ B hB (by linarith [Nat.le_ceil B]) t (le_of_lt ht)
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      obtain ⟨hc, -, -⟩ := hGgood w hw
      exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        (continuous_pi fun i => (hc _ i N).comp NNReal.continuous_coe)).continuousAt
    · have : (fun t => Y t w) = fun _ => 0 := by funext t; simp [Y, hw]
      rw [this]; exact continuous_const
  · -- measurability
    intro t
    refine measurable_of_tendsto_metrizable' atTop (f := fun n w =>
      if w ∈ G then X (qseq t n) w else 0) (fun n => ?_) ?_
    · exact Measurable.ite hGm (measurable_eval' hXm _) measurable_const
    · rw [tendsto_pi_nhds]
      intro w
      by_cases hw : w ∈ G
      · simp only [if_pos hw]; exact hYconv w hw t
      · simp only [if_neg hw, Y]; exact tendsto_const_nhds
  · -- modification
    intro t
    set N : ℕ := ⌈(t : ℝ)⌉₊
    have htN : t ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
    have hGae : ∀ᵐ w ∂P, w ∈ G := by
      rw [ae_iff]; simpa [G] using hT0
    filter_upwards [hGae, ae_all_iff.mpr fun R => ae_all_iff.mpr fun i => hYcX R i N t htN]
      with w hw hYt
    obtain ⟨-, -, hbd⟩ := hGgood w hw
    obtain ⟨B, hB⟩ := hbd N
    set R : ℕ := ⌈max B ‖X t w‖⌉₊
    have hBR : B ≤ (R : ℝ) + 1 := by
      have := Nat.le_ceil (max B ‖X t w‖); have := le_max_left B ‖X t w‖; linarith
    rw [hYval w hw N R B hB hBR t htN]
    conv_rhs => rw [euclid_eq_symm (X t w)]
    congr 1; funext i
    rw [hYt R i, fR_eq i]
    have := Nat.le_ceil (max B ‖X t w‖); have := le_max_right B ‖X t w‖; linarith

end EthierKurtz.C1


open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => Y t w)) ∧ (∀ t, Measurable (Y t)) ∧
              ∀ t, Y t =ᵐ[P] X t := by
  intro Ω m P hP X hX
  obtain ⟨K, hK⟩ := hgrowth
  have hK0 : 0 ≤ K := by
    have h := (hK 0 0).1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h
    exact (norm_nonneg _).trans h
  exact EthierKurtz.C1.exists_continuous_modification a b ha hb hnonneg hlocal hK0 hK μ P X hX
