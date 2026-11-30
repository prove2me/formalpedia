-- Prove2me | solution 1 for SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy_full
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:53.478384+00:00
-- url     : https://prove2.me/submissions/2e08105c-9099-44cb-9acf-cf8ccaa374a4

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_07.hex_e2.Thm_SeveralComplexVariables_norm_multiIndexMonomial_le
public import Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
public import Theorems.hex_95.hex_70.Thm_SeveralComplexVariables_norm_polydiscCauchyCoeff_le
public import Theorems.hex_75.hex_c7.Thm_SeveralComplexVariables_hasSum_polydiscCauchySeries
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


section
@[expose] public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
private lemma hasSum_antidiagonalTuple_geometric {K : Type*} [NormedField K] [CompleteSpace K]
    {d : ℕ} (x : Fin d → K)
    (hx : ∀ i, ‖x i‖ < 1) :
    HasSum (fun n : ℕ => ∑ m ∈ Finset.Nat.antidiagonalTuple d n, ∏ i, x i ^ m i)
      (∏ i, (1 - x i)⁻¹) := by
  have h := hasSum_pi_geometric x hx
  let e := Finset.Nat.sigmaAntidiagonalTupleEquivTuple d
  have he0 : HasSum
      ((fun m : Fin d → ℕ => ∏ i, x i ^ m i) ∘ e)
      (∏ i, (1 - x i)⁻¹) := e.hasSum_iff.mpr h
  have he : HasSum
      (fun p : Σ n, Finset.Nat.antidiagonalTuple d n =>
        ∏ i, x i ^ (p.2 : Fin d → ℕ) i)
      (∏ i, (1 - x i)⁻¹) := by
    convert he0 using 1
    · ext p
      rfl
  have hfin : ∀ n, HasSum
      (fun m : Finset.Nat.antidiagonalTuple d n => ∏ i, x i ^ (m : Fin d → ℕ) i)
      (∑ m ∈ Finset.Nat.antidiagonalTuple d n, ∏ i, x i ^ m i) := by
    intro n
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype (f := fun m : Finset.Nat.antidiagonalTuple d n =>
      ∏ i, x i ^ (m : Fin d → ℕ) i)
  exact he.sigma hfin
omit [CompleteSpace E] in
private lemma norm_polydiscCauchySeries_mul_pow_le {d : ℕ} {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R M r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖polydiscCauchySeries f c R n‖ * r ^ n ≤
      M * ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (r * R⁻¹) ^ (m : Fin d → ℕ) i := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c (by
    intro i _
    simp [mem_closedBall, dist_self, hR.le]))
  rw [polydiscCauchySeries]
  calc
    ‖∑ m : Finset.Nat.antidiagonalTuple d n,
        (multiIndexMonomial (m : Fin d → ℕ)
          (Finset.Nat.mem_antidiagonalTuple.mp m.property)).smulRight
            (polydiscCauchyCoeff f c R m)‖ * r ^ n
        ≤ (∑ m : Finset.Nat.antidiagonalTuple d n,
            ‖(multiIndexMonomial (m : Fin d → ℕ)
              (Finset.Nat.mem_antidiagonalTuple.mp m.property)).smulRight
                (polydiscCauchyCoeff f c R m)‖) * r ^ n := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (∑ _m : Finset.Nat.antidiagonalTuple d n, M * R⁻¹ ^ n) * r ^ n := by
          gcongr with m
          rw [ContinuousMultilinearMap.norm_smulRight]
          calc
            ‖multiIndexMonomial (m : Fin d → ℕ)
                (Finset.Nat.mem_antidiagonalTuple.mp m.property)‖ *
                  ‖polydiscCauchyCoeff f c R m‖
                ≤ 1 * (M * R⁻¹ ^ (∑ i, (m : Fin d → ℕ) i)) := by
                  gcongr
                  · exact norm_multiIndexMonomial_le _ _
                  · exact norm_polydiscCauchyCoeff_le hR hM _
            _ = M * R⁻¹ ^ n := by
                  rw [Finset.Nat.mem_antidiagonalTuple.mp m.property]
                  ring
      _ = M * ∑ m : Finset.Nat.antidiagonalTuple d n,
          ∏ i, (r * R⁻¹) ^ (m : Fin d → ℕ) i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum,
          Finset.Nat.mem_antidiagonalTuple.mp m.property]
        ring
omit [CompleteSpace E] in
private lemma summable_norm_polydiscCauchySeries_mul_pow {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M r : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) (hrR : r < R)
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    Summable fun n => ‖polydiscCauchySeries f c R n‖ * r ^ n := by
  have hq0 : 0 ≤ r * R⁻¹ := mul_nonneg hr (inv_nonneg.mpr hR.le)
  have hq1 : r * R⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hR]
    exact hrR
  have hq1norm : ∀ _i : Fin d, ‖(r * R⁻¹ : ℝ)‖ < 1 := fun _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hseries : HasSum (fun n : ℕ =>
      ∑ m ∈ Finset.Nat.antidiagonalTuple d n,
        ∏ i, (r * R⁻¹) ^ (m : Fin d → ℕ) i)
      (∏ _i : Fin d, (1 - r * R⁻¹)⁻¹) :=
    hasSum_antidiagonalTuple_geometric (K := ℝ) (fun _ => r * R⁻¹) hq1norm
  have hgeom : Summable fun n : ℕ =>
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (r * R⁻¹) ^ (m : Fin d → ℕ) i := by
    exact hseries.summable.congr fun n =>
      (Finset.sum_finset_coe
        (fun m : Fin d → ℕ => ∏ i, (r * R⁻¹) ^ m i)
        (Finset.Nat.antidiagonalTuple d n)).symm
  have hmajor : Summable fun n => M *
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        ∏ i, (r * R⁻¹) ^ (m : Fin d → ℕ) i := hgeom.mul_left M
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    (norm_polydiscCauchySeries_mul_pow_le hR hr hM) ?_
  exact hmajor
end SeveralComplexVariables
end
end

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (polydiscCauchySeries f c R) c (ENNReal.ofReal R) := by
  refine ⟨?_, ENNReal.ofReal_pos.mpr hR, ?_⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro q hq
    have hqtop : q ≠ ⊤ := ne_top_of_lt hq
    have hqR : (q.toNNReal : ℝ) < R := by
      have H := (ENNReal.toReal_lt_toReal hqtop ENNReal.ofReal_ne_top).mpr hq
      simpa [ENNReal.toReal_ofReal hR.le, ENNReal.coe_toNNReal_eq_toReal] using H
    simpa [ENNReal.coe_toNNReal hqtop] using
      (polydiscCauchySeries f c R).le_radius_of_summable_norm
        (summable_norm_polydiscCauchySeries_mul_pow hR q.toNNReal.coe_nonneg hqR hM)
  · intro h hh
    let r : ℝ≥0 := ⟨R, hR.le⟩
    have hr : (r : ℝ≥0∞) = ENNReal.ofReal R := by
      rw [ENNReal.coe_nnreal_eq]
      rfl
    rw [← hr, Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_lt_coe] at hh
    exact hasSum_polydiscCauchySeries hR
      (fun i => (norm_le_pi_norm h i).trans_lt hh) hfc hfa hM
end SeveralComplexVariables
