-- Prove2me | solution 1 for GenEllipPot.Potential.quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:36:48.152913+00:00
-- url     : https://prove2.me/submissions/47d360a2-f524-4f3b-8511-6db280dcad0b

import Mathlib
import Definitions.hex_e1.hex_36.Def_GenEllipPot_Potential_Model

open MeasureTheory Matrix ProbabilityTheory GenEllipPot.Potential

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ)
    (M : Model Ω μ d) (t : ℕ) (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, M.A t ω ⬝ᵥ (postCov μ M.F M.Θ t ω *ᵥ M.A t ω) ≤ 1 := by
  have hG : M.F t ≤ ‹MeasurableSpace Ω› := M.F.le t
  let θ : Fin d → Ω → ℝ := fun i ω => M.Θ ω i
  let a : Fin d → Ω → ℝ := fun i ω => M.A t ω i
  let m : Fin d → Ω → ℝ := fun i => μ[θ i | (M.F t)]
  have hθm : ∀ i, Measurable (θ i) := fun i => (measurable_pi_apply i).comp M.measurable_Θ
  have haG : ∀ i, StronglyMeasurable[(M.F t)] (a i) := fun i =>
    ((measurable_pi_apply i).comp (M.measurable_A t ht)).stronglyMeasurable
  have ham : ∀ i, Measurable (a i) := fun i => (haG i).measurable.mono hG le_rfl
  have hmG : ∀ i, StronglyMeasurable[(M.F t)] (m i) := fun i => stronglyMeasurable_condExp
  have hmm : ∀ i, Measurable (m i) := fun i => (hmG i).measurable.mono hG le_rfl
  have hθb : ∀ᵐ ω ∂μ, ∀ i, |θ i ω| ≤ 1 := by
    filter_upwards [M.norm_Θ] with ω hω i
    have h1 : M.Θ ω i * M.Θ ω i ≤ M.Θ ω ⬝ᵥ M.Θ ω :=
      Finset.single_le_sum (f := fun j => M.Θ ω j * M.Θ ω j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have : |M.Θ ω i| ≤ 1 := by
      apply abs_le_one_iff_mul_self_le_one.2; linarith
    exact this
  have habb : ∀ᵐ ω ∂μ, ∀ i, |a i ω| ≤ 1 := by
    filter_upwards [M.norm_A t ht] with ω hω i
    have h1 : M.A t ω i * M.A t ω i ≤ M.A t ω ⬝ᵥ M.A t ω :=
      Finset.single_le_sum (f := fun j => M.A t ω j * M.A t ω j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have : |M.A t ω i| ≤ 1 := by
      apply abs_le_one_iff_mul_self_le_one.2; linarith
    exact this
  have hθb' : ∀ i, ∀ᵐ ω ∂μ, |θ i ω| ≤ ((1 : NNReal) : ℝ) := fun i => by
    filter_upwards [hθb] with ω h; simpa using h i
  have hmb : ∀ i, ∀ᵐ ω ∂μ, |m i ω| ≤ 1 := fun i => by
    have := ae_bdd_condExp_of_ae_bdd (m := M.F t) (R := 1) (hθb' i)
    filter_upwards [this] with ω h; simpa using h
  have hmbb : ∀ᵐ ω ∂μ, ∀ i, |m i ω| ≤ 1 := ae_all_iff.2 hmb
  have intb : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ᵐ ω ∂μ, |f ω| ≤ C) → Integrable f μ :=
    fun f C hf h => Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [h] with ω hω; simpa using hω)
  have hθi : ∀ i, Integrable (θ i) μ := fun i => intb _ 1 (hθm i) (by
    filter_upwards [hθb] with ω h; exact h i)
  -- the pointwise products
  let W : Fin d → Fin d → Ω → ℝ := fun i j ω => (θ i ω - m i ω) * (θ j ω - m j ω)
  have hWi : ∀ i j, Integrable (fun ω => a i ω * a j ω * W i j ω) μ := fun i j =>
    intb _ 4 (by
      have := (ham i).mul (ham j)
      exact this.mul (((hθm i).sub (hmm i)).mul ((hθm j).sub (hmm j)))) (by
      filter_upwards [habb, hθb, hmbb] with ω h1 h2 h3
      have e1 := h1 i; have e2 := h1 j; have e3 := h2 i; have e4 := h2 j
      have e5 := h3 i; have e6 := h3 j
      simp only [W, abs_mul]
      have b1 : |θ i ω - m i ω| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have b2 : |θ j ω - m j ω| ≤ 2 := (abs_sub _ _).trans (by linarith)
      calc |a i ω| * |a j ω| * (|θ i ω - m i ω| * |θ j ω - m j ω|) ≤ 1 * 1 * (2 * 2) := by
            gcongr
        _ = 4 := by norm_num)
  have hWint : ∀ i j, Integrable (W i j) μ := fun i j =>
    intb _ 4 (((hθm i).sub (hmm i)).mul ((hθm j).sub (hmm j))) (by
      filter_upwards [hθb, hmbb] with ω h2 h3
      have e3 := h2 i; have e4 := h2 j
      have e5 := h3 i; have e6 := h3 j
      simp only [W, abs_mul]
      have b1 : |θ i ω - m i ω| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have b2 : |θ j ω - m j ω| ≤ 2 := (abs_sub _ _).trans (by linarith)
      calc |θ i ω - m i ω| * |θ j ω - m j ω| ≤ 2 * 2 := by gcongr
        _ = 4 := by norm_num)
  have step1 : ∀ i j, (fun ω => a i ω * a j ω * μ[W i j | (M.F t)] ω) =ᵐ[μ]
      μ[fun ω => a i ω * a j ω * W i j ω | (M.F t)] := fun i j => by
    have := condExp_mul_of_stronglyMeasurable_left (m := M.F t) (μ := μ)
      (f := fun ω => a i ω * a j ω) (g := W i j) ((haG i).mul (haG j)) (hWi i j) (hWint i j)
    exact this.symm
  have step1' : ∀ᵐ ω ∂μ, ∀ i j, a i ω * a j ω * μ[W i j | (M.F t)] ω =
      μ[fun ω => a i ω * a j ω * W i j ω | (M.F t)] ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => step1 i j
  -- Z and c
  let Z : Ω → ℝ := fun ω => ∑ i, a i ω * θ i ω
  let c : Ω → ℝ := fun ω => ∑ i, a i ω * m i ω
  have hZm : Measurable Z := Finset.measurable_sum _ fun i _ => (ham i).mul (hθm i)
  have hZb : ∀ᵐ ω ∂μ, |Z ω| ≤ 1 := by
    filter_upwards [M.norm_A t ht, M.norm_Θ] with ω h1 h2
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i ω) (fun i => θ i ω)
    have e1 : ∑ i, a i ω ^ 2 ≤ 1 := by
      refine le_trans (le_of_eq ?_) h1
      simp [a, dotProduct, sq]
    have e2 : ∑ i, θ i ω ^ 2 ≤ 1 := by
      refine le_trans (le_of_eq ?_) h2
      simp [θ, dotProduct, sq]
    have : Z ω ^ 2 ≤ 1 := by
      calc Z ω ^ 2 ≤ (∑ i, a i ω ^ 2) * ∑ i, θ i ω ^ 2 := cs
        _ ≤ 1 * 1 := by
          gcongr
        _ = 1 := by norm_num
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hZmem : MemLp Z 2 μ := MemLp.of_bound hZm.aestronglyMeasurable 1
    (by filter_upwards [hZb] with ω h; simpa using h)
  have hZi : Integrable Z μ := hZmem.integrable (by norm_num)
  have hZ2i : Integrable (Z ^ 2) μ := hZmem.integrable_sq
  have hai : ∀ i, Integrable (fun ω => a i ω * θ i ω) μ := fun i =>
    intb _ 1 ((ham i).mul (hθm i)) (by
      filter_upwards [habb, hθb] with ω h1 h2
      rw [abs_mul]
      calc |a i ω| * |θ i ω| ≤ 1 * 1 := by gcongr <;> [exact h1 i; exact h2 i]
        _ = 1 := by norm_num)
  have hcond : μ[Z | (M.F t)] =ᵐ[μ] c := by
    have h1 : μ[Z | (M.F t)] =ᵐ[μ] ∑ i, μ[fun ω => a i ω * θ i ω | (M.F t)] := by
      have := condExp_finset_sum (μ := μ) (m := M.F t) (s := Finset.univ)
        (f := fun i ω => a i ω * θ i ω) (fun i _ => hai i)
      have hZeq : Z = ∑ i, fun ω => a i ω * θ i ω := by
        ext ω; simp [Z]
      rw [hZeq]; exact this
    have h2 : ∀ i, μ[fun ω => a i ω * θ i ω | (M.F t)] =ᵐ[μ] fun ω => a i ω * m i ω := fun i =>
      condExp_mul_of_stronglyMeasurable_left (haG i) (hai i) (hθi i)
    have h2' := ae_all_iff.2 h2
    filter_upwards [h1, h2'] with ω e1 e2
    rw [e1]
    simp only [Finset.sum_apply, c]
    exact Finset.sum_congr rfl fun i _ => e2 i
  -- main identity
  have hsq : (fun ω => ∑ i, ∑ j, a i ω * a j ω * W i j ω) = fun ω => (Z ω - c ω) ^ 2 := by
    ext ω
    simp only [W, Z, c]
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hL : ∀ᵐ ω ∂μ, M.A t ω ⬝ᵥ (postCov μ M.F M.Θ t ω *ᵥ M.A t ω) =
      μ[fun ω => (Z ω - c ω) ^ 2 | (M.F t)] ω := by
    have hsum : μ[fun ω => ∑ i, ∑ j, a i ω * a j ω * W i j ω | (M.F t)] =ᵐ[μ]
        ∑ i, ∑ j, μ[fun ω => a i ω * a j ω * W i j ω | (M.F t)] := by
      have h1 := condExp_finset_sum (μ := μ) (m := M.F t) (s := Finset.univ)
        (f := fun i ω => ∑ j, a i ω * a j ω * W i j ω)
        (fun i _ => integrable_finset_sum _ fun j _ => hWi i j)
      have h2 : ∀ i, μ[fun ω => ∑ j, a i ω * a j ω * W i j ω | (M.F t)] =ᵐ[μ]
          ∑ j, μ[fun ω => a i ω * a j ω * W i j ω | (M.F t)] := fun i => by
        have := condExp_finset_sum (μ := μ) (m := M.F t) (s := Finset.univ)
          (f := fun j ω => a i ω * a j ω * W i j ω) (fun j _ => hWi i j)
        have hh : (fun ω => ∑ j, a i ω * a j ω * W i j ω) = ∑ j, fun ω => a i ω * a j ω * W i j ω := by
          ext ω; simp
        rw [hh]; exact this
      have h2' := ae_all_iff.2 h2
      have hh : (fun ω => ∑ i, ∑ j, a i ω * a j ω * W i j ω) =
          ∑ i, fun ω => ∑ j, a i ω * a j ω * W i j ω := by ext ω; simp
      rw [hh]
      filter_upwards [h1, h2'] with ω e1 e2
      rw [e1]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [e2 i]; simp only [Finset.sum_apply]
    rw [hsq] at hsum
    filter_upwards [hsum, step1'] with ω e1 e2
    rw [e1]
    simp only [dotProduct, mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := e2 i j
    simp only [postCov, W, m, θ] at this ⊢
    rw [← this]
    simp only [a]; ring
  have hcc : c =ᵐ[μ] μ[Z | (M.F t)] := hcond.symm
  have hvar : μ[fun ω => (Z ω - c ω) ^ 2 | (M.F t)] =ᵐ[μ] Var[Z; μ | (M.F t)] := by
    unfold condVar
    apply condExp_congr_ae
    filter_upwards [hcc] with ω h
    simp [h]
  have hvar2 := condVar_ae_eq_condExp_sq_sub_sq_condExp hG hZmem
  have hmono : μ[Z ^ 2 | (M.F t)] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | (M.F t)] := by
    apply condExp_mono hZ2i (integrable_const _)
    filter_upwards [hZb] with ω h
    have : Z ω ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Z ω), sq_abs (Z ω)]
    simpa using this
  have hone : μ[fun _ => (1 : ℝ) | (M.F t)] = fun _ => 1 := condExp_const hG 1
  filter_upwards [hL, hvar, hvar2, hmono] with ω e1 e2 e3 e4
  rw [e1, e2]
  rw [hone] at e4
  have : Var[Z; μ | (M.F t)] ω = (μ[Z ^ 2 | (M.F t)] ω - μ[Z | (M.F t)] ω ^ 2) := e3
  rw [this]
  simp only [Pi.sub_apply, Pi.pow_apply] at *
  nlinarith [sq_nonneg (μ[Z | (M.F t)] ω)]
