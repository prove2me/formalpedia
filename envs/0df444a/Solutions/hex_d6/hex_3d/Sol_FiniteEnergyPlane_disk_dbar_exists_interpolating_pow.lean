-- Prove2me | solution 1 for FiniteEnergyPlane.disk_dbar_exists_interpolating_pow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T15:08:33.529398+00:00
-- url     : https://prove2.me/submissions/d057af2d-3066-4aa8-b2d7-8d02f6fec5f0

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_5a.hex_02.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_eqOn_closedBall
import Theorems.hex_9a.hex_40.Thm_FiniteEnergyPlane_exists_holomorphic_im_eq_on_sphere
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.hex_b0.hex_9d.Thm_FiniteEnergyPlane_disk_riemannHilbert_eq_zero_of_zeros
import Theorems.hex_d3.hex_e7.Thm_JHolomorphic_contDiff_integral_inv_sub_smul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! Sketch of `disk_dbar_exists_interpolating_pow` over its children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set ComplexConjugate
open scoped ContDiff Real

/-- Holomorphic maps satisfy `∂ₛg + i ∂ₜg = 0`. -/
lemma mm_ds_add_I_dt_of_differentiableAt {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    ds g z + Complex.I * dt g z = 0 := by
  have h := (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [ds, dt, h, ContinuousLinearMap.coe_restrictScalars']
  have : fderiv ℂ g z Complex.I = Complex.I * fderiv ℂ g z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [this, ← mul_assoc, Complex.I_mul_I]; ring

lemma mm_conj_mul_self {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : conj ζ * ζ = 1 := by
  have h1 : ‖ζ‖ = 1 := by simpa using hζ
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp

/-- On the unit circle, `Im(ζ̄ᵏ x) = 0` iff `x ∈ ℝ ζᵏ`. -/
lemma mm_exists_smul_of_im_eq_zero {ζ x : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (k : ℕ)
    (h : (conj ζ ^ k * x).im = 0) : ∃ s : ℝ, x = s • ζ ^ k := by
  refine ⟨(conj ζ ^ k * x).re, ?_⟩
  have hx : ((conj ζ ^ k * x).re : ℂ) = conj ζ ^ k * x := Complex.ext (by simp) (by simp [h])
  rw [Complex.real_smul, hx, mul_comm (conj ζ ^ k), mul_assoc, ← mul_pow,
    mm_conj_mul_self hζ, one_pow, mul_one]

/-- The homogeneous solutions. -/
noncomputable def mmP {k : ℕ} (b : Fin k → ℂ) (s : ℝ) (x : ℂ) : ℂ :=
  (s : ℂ) * x ^ k + ∑ j : Fin k, (b j * x ^ (j : ℕ) + conj (b j) * x ^ (2 * k - j))

lemma mmP_differentiable {k : ℕ} (b : Fin k → ℂ) (s : ℝ) : Differentiable ℂ (mmP b s) := by
  unfold mmP; fun_prop

lemma mmP_contDiff {k : ℕ} (b : Fin k → ℂ) (s : ℝ) : ContDiff ℝ ∞ (mmP b s) := by
  unfold mmP
  apply ContDiff.add (contDiff_const.mul (contDiff_id.pow k))
  apply ContDiff.sum; intro j _
  exact (contDiff_const.mul (contDiff_id.pow _)).add (contDiff_const.mul (contDiff_id.pow _))

lemma mmP_im {k : ℕ} (b : Fin k → ℂ) (s : ℝ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (conj ζ ^ k * mmP b s ζ).im = 0 := by
  have h1 := mm_conj_mul_self hζ
  unfold mmP
  rw [mul_add, Finset.mul_sum, Complex.add_im, Complex.im_sum]
  have h0 : (conj ζ ^ k * ((s : ℂ) * ζ ^ k)).im = 0 := by
    rw [mul_left_comm, ← mul_pow, h1, one_pow, mul_one, Complex.ofReal_im]
  rw [h0, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  have hj : (j : ℕ) ≤ k := le_of_lt j.isLt
  set u := ζ ^ (k - j) with hu
  have e1 : conj ζ ^ k * ζ ^ (j : ℕ) = conj u := by
    have hk : conj ζ ^ k = conj ζ ^ (k - j) * conj ζ ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hu, map_pow, hk, mul_assoc, ← mul_pow, h1, one_pow, mul_one]
  have e2 : conj ζ ^ k * ζ ^ (2 * k - j) = u := by
    rw [hu, show 2 * k - j = k + (k - j) by omega, pow_add, ← mul_assoc, ← mul_pow, h1, one_pow,
      one_mul]
  rw [mul_add, mul_left_comm, e1, mul_left_comm, e2]
  rw [Complex.add_im]
  have : conj (b j * conj u) = conj (b j) * u := by rw [map_mul, Complex.conj_conj]
  rw [← this, Complex.conj_im]; ring

lemma mmP_coeff_zero {k : ℕ} (b : Fin k → ℂ) (s : ℝ)
    (h : ∀ x ∈ closedBall (0 : ℂ) 1, mmP b s x = 0) : b = 0 ∧ s = 0 := by
  classical
  let Q : Polynomial ℂ := Polynomial.C (s : ℂ) * Polynomial.X ^ k +
    ∑ j : Fin k, (Polynomial.C (b j) * Polynomial.X ^ (j : ℕ) +
      Polynomial.C (conj (b j)) * Polynomial.X ^ (2 * k - j))
  have hQ : ∀ x, Q.eval x = mmP b s x := by
    intro x; simp [Q, mmP, Polynomial.eval_finset_sum]
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := closedBall (0 : ℂ) 1)
    · intro x hx; simp [Polynomial.IsRoot, hQ, h x hx]
    · exact infinite_of_mem_nhds 0 (closedBall_mem_nhds 0 one_pos)
  have hcoef : ∀ m : ℕ, Q.coeff m = (if m = k then (s : ℂ) else 0) +
      ∑ j : Fin k, ((if m = (j : ℕ) then b j else 0) +
        (if m = 2 * k - j then conj (b j) else 0)) := by
    intro m
    simp only [Q, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    congr 1
    · split_ifs <;> simp
    · apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  constructor
  · funext i
    have := hcoef i
    rw [hQ0, Polynomial.coeff_zero] at this
    have hik : (i : ℕ) ≠ k := ne_of_lt i.isLt
    rw [if_neg hik, zero_add, Finset.sum_add_distrib] at this
    have h2 : ∑ j : Fin k, (if (i : ℕ) = 2 * k - j then conj (b j) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg]; have := j.isLt; have := i.isLt; omega
    have h3 : ∑ j : Fin k, (if (i : ℕ) = (j : ℕ) then b j else 0) = b i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [if_neg]; intro h; exact hji (Fin.ext h.symm)
      · simp
    rw [h2, h3, add_zero] at this
    simp [← this]
  · have := hcoef k
    rw [hQ0, Polynomial.coeff_zero, if_pos rfl] at this
    have h2 : ∑ j : Fin k, ((if k = (j : ℕ) then b j else 0) +
        (if k = 2 * k - j then conj (b j) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have := j.isLt
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [h2, add_zero] at this
    exact_mod_cast this.symm

theorem disk_dbar_exists_interpolating_pow_aux (k : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ = f ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∃ s : ℝ, w ζ = s • ζ ^ k) ∧
      (∀ j, w (z j) = c j) ∧ w 1 = r := by
  classical
  -- particular solution
  obtain ⟨F, hFc, hFs, hFeq⟩ := exists_contDiff_hasCompactSupport_eqOn_closedBall f hf
  obtain ⟨hSc, hSeq⟩ := JHolomorphic.contDiff_integral_inv_sub_smul F hFc hFs
  set S : ℂ → ℂ := fun x => ∫ ζ, (x - ζ)⁻¹ • F ζ with hS
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℂ → ℂ, v0 = fun x => ((2 * π : ℂ))⁻¹ * S x := ⟨_, rfl⟩
  have hv0c : ContDiff ℝ ∞ v0 := by rw [hv0]; exact contDiff_const.mul hSc
  have hv0d : ∀ x, DifferentiableAt ℝ v0 x :=
    fun x => (hv0c.differentiable (by simp)) x
  have hv0eq : ∀ x, ds v0 x + Complex.I * dt v0 x = F x := by
    intro x
    have hSd : DifferentiableAt ℝ S x := (hSc.differentiable (by simp)) x
    simp only [ds, dt]
    rw [hv0, fderiv_const_mul hSd]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have := hSeq x
    simp only [smul_eq_mul] at this
    rw [mul_left_comm, ← mul_add, this, ← mul_assoc, inv_mul_cancel₀ (by
      simp [Real.pi_ne_zero])]
    ring
  -- boundary correction
  let ψ : ℂ → ℝ := fun x => -(conj x ^ k * v0 x).im
  have hψ : ContDiff ℝ ∞ ψ := by
    have : ContDiff ℝ ∞ (fun x : ℂ => conj x ^ k * v0 x) :=
      (Complex.conjCLE.contDiff.pow k).mul hv0c
    exact (Complex.imCLM.contDiff.comp this).neg
  obtain ⟨H, hHc, hHd, hHim⟩ := exists_holomorphic_im_eq_on_sphere ψ hψ
  let w0 : ℂ → ℂ := fun x => v0 x + x ^ k * H x
  have hw0im : ∀ ζ ∈ sphere (0 : ℂ) 1, (conj ζ ^ k * w0 ζ).im = 0 := by
    intro ζ hζ
    have h1 := mm_conj_mul_self hζ
    show (conj ζ ^ k * (v0 ζ + ζ ^ k * H ζ)).im = 0
    rw [mul_add, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul, Complex.add_im, hHim ζ hζ]
    show _ + (-(conj ζ ^ k * v0 ζ).im) = 0
    ring
  -- interpolation by homogeneous solutions
  let L : (Fin k → ℂ) × ℝ →ₗ[ℝ] (Fin k → ℂ) × ℝ :=
    { toFun := fun p => (fun i => mmP p.1 p.2 (z i), (mmP p.1 p.2 1).re)
      map_add' := by
        intro p q
        have e : ∀ x, mmP (p.1 + q.1) (p.2 + q.2) x = mmP p.1 p.2 x + mmP q.1 q.2 x := by
          intro x
          simp only [mmP, Pi.add_apply, map_add, Complex.ofReal_add]
          rw [← add_add_add_comm, ← Finset.sum_add_distrib]
          congr 1
          · ring
          · apply Finset.sum_congr rfl; intro j _; ring
        ext i
        · simp [e]
        · simp [e]
      map_smul' := by
        intro a p
        have e : ∀ x, mmP (a • p.1) (a * p.2) x = (a : ℂ) * mmP p.1 p.2 x := by
          intro x
          simp only [mmP, Pi.smul_apply, Complex.real_smul, map_mul,
            Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_mul, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · apply Finset.sum_congr rfl; intro j _; ring
        ext i
        · simp [e]
        · simp [e] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp1 : ∀ i, mmP p.1 p.2 (z i) = 0 := fun i => congrFun (congrArg Prod.fst hp) i
    have hp2 : (mmP p.1 p.2 1).re = 0 := congrArg Prod.snd hp
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hp3 : mmP p.1 p.2 1 = 0 := by
      have := mmP_im p.1 p.2 h1s
      simp only [map_one, one_pow, one_mul] at this
      exact Complex.ext hp2 this
    have hzero := disk_riemannHilbert_eq_zero_of_zeros (fun _ => 0) contDiffOn_const
      (fun t => ccwLoop 1 t ^ k) ?_ k (hasLoopWind_ccwLoop_pow k) (mmP p.1 p.2)
      (mmP_contDiff p.1 p.2).contDiffOn ?_ ?_ (Finset.univ.image z) {1} ?_ ?_ ?_ ?_
    · obtain ⟨hb, hs⟩ := mmP_coeff_zero p.1 p.2 hzero
      exact Prod.ext hb hs
    · unfold ccwLoop
      have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
      exact (contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))).pow k
    · intro x _
      simp only [ContinuousLinearMap.zero_apply, add_zero]
      exact mm_ds_add_I_dt_of_differentiableAt ((mmP_differentiable p.1 p.2) x)
    · intro t
      have hs : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by
        simp only [ccwLoop, mem_sphere, dist_zero_right, Complex.ofReal_one, one_mul]
        exact Complex.norm_exp_ofReal_mul_I _
      exact mm_exists_smul_of_im_eq_zero hs k (mmP_im p.1 p.2 hs)
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hzD i
    · intro x hx; simp at hx; simp [hx]
    · rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]; omega
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hp1 i
      · simp at hx; rw [hx]; exact hp3
  have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
  obtain ⟨p, hp⟩ := hLsurj (fun i => c i - w0 (z i), r - (w0 1).re)
  have hp1 : ∀ i, mmP p.1 p.2 (z i) = c i - w0 (z i) :=
    fun i => congrFun (congrArg Prod.fst hp) i
  have hp2 : (mmP p.1 p.2 1).re = r - (w0 1).re := congrArg Prod.snd hp
  -- the solution
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun x => x ^ k * H x + mmP p.1 p.2 x := ⟨_, rfl⟩
  have hgc : ContDiffOn ℝ ∞ g (closedBall 0 1) := by
    rw [hg]; exact ((contDiff_id.pow k).contDiffOn.mul hHc).add (mmP_contDiff p.1 p.2).contDiffOn
  have hgv : ∀ x, g x = x ^ k * H x + mmP p.1 p.2 x := fun x => by rw [hg]
  refine ⟨fun x => v0 x + g x, hv0c.contDiffOn.add hgc, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hgd : DifferentiableAt ℂ g ζ := by
      rw [hg]
      apply DifferentiableAt.add _ ((mmP_differentiable p.1 p.2) ζ)
      exact (differentiableAt_id.pow k).mul ((hHd ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ))
    have hsum : ds (fun x => v0 x + g x) ζ + Complex.I * dt (fun x => v0 x + g x) ζ =
        (ds v0 ζ + Complex.I * dt v0 ζ) + (ds g ζ + Complex.I * dt g ζ) := by
      have hfd := ((hv0d ζ).hasFDerivAt.add (hgd.restrictScalars ℝ).hasFDerivAt).fderiv
      have hfd' : fderiv ℝ (fun x => v0 x + g x) ζ = fderiv ℝ v0 ζ + fderiv ℝ g ζ := hfd
      simp only [ds, dt]
      rw [hfd']
      simp only [ContinuousLinearMap.add_apply]; ring
    rw [hsum, hv0eq, mm_ds_add_I_dt_of_differentiableAt hgd, add_zero]
    exact hFeq (ball_subset_closedBall hζ)
  · intro ζ hζ
    apply mm_exists_smul_of_im_eq_zero hζ k
    have := hw0im ζ hζ
    have h2 := mmP_im p.1 p.2 hζ
    simp only [w0] at this
    simp only [hgv, mul_add, Complex.add_im] at this h2 ⊢
    linarith
  · intro i
    simp only [hgv, hp1 i, w0]; ring
  · have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hw1 : (w0 1).im = 0 := by simpa using hw0im 1 h1s
    have hP1 : (mmP p.1 p.2 1).im = 0 := by simpa using mmP_im p.1 p.2 h1s
    simp only [w0] at hw1 hp2
    apply Complex.ext
    · simp only [hgv, Complex.add_re, Complex.ofReal_re] at hp2 ⊢
      linarith
    · simp only [hgv, Complex.add_im, Complex.ofReal_im] at hw1 ⊢
      linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (k : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ = f ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∃ s : ℝ, w ζ = s • ζ ^ k) ∧
      (∀ j, w (z j) = c j) ∧ w 1 = r :=
  disk_dbar_exists_interpolating_pow_aux k f hf z hz hzD c r
