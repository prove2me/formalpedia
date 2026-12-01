-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.secondMomentFromRenewalBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:04:28.18175+00:00
-- url     : https://prove2.me/submissions/d31a95cc-75a9-4a59-96fa-dc37134faf4c

import Mathlib
import Theorems.hex_59.hex_31.Thm_Kyprianou_Ch06_WorkerC1_finiteSquareBoundTwoMulAdd
import Theorems.hex_e8.hex_78.Thm_Kyprianou_Ch06_WorkerC1_geometricTsumTwoMulAdd
set_option autoImplicit false
open MeasureTheory

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Nat → Omega → Real) (a c : Real)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : c = 1 - a)
    (hD0 : ∀ i w, 0 ≤ D i w) (hD1 : ∀ i w, D i w ≤ 1)
    (hInt : ∀ i, Integrable (D i) P)
    (hExp : ∀ i, (∫ w, D i w ∂P) = a ^ i) (N : Nat) :
    (∫ w, ((c * ∑ i ∈ Finset.range N, D i w)^2) ∂P) ≤ 1 + a := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hpt : ∀ w, ((c * ∑ i ∈ Finset.range N, D i w)^2)
      ≤ c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * D i w)) := by
    intro w
    have hfin := Kyprianou.Ch06.WorkerC1.finiteSquareBoundTwoMulAdd
      (fun i => D i w) (fun i => hD0 i w) (fun i => hD1 i w) N
    have heq : (c * ∑ i ∈ Finset.range N, D i w)^2
        = c ^ 2 * ((∑ i ∈ Finset.range N, D i w)^2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hfin (sq_nonneg c)
  have hAES : ∀ i, AEStronglyMeasurable (D i) P :=
    fun i => (hInt i).aestronglyMeasurable
  have hfun_eq : (fun w => ∑ i ∈ Finset.range N, D i w)
        = (∑ i ∈ Finset.range N, D i) := by
    funext w
    rw [Finset.sum_apply]
  have hAES_sum : AEStronglyMeasurable (fun w => ∑ i ∈ Finset.range N, D i w) P := by
    rw [hfun_eq]
    exact Finset.aestronglyMeasurable_sum (Finset.range N) (fun i _ => hAES i)
  have hAES_c : AEStronglyMeasurable (fun w => c * ∑ i ∈ Finset.range N, D i w) P :=
    aestronglyMeasurable_const.mul hAES_sum
  have hAES_sq : AEStronglyMeasurable (fun w => ((c * ∑ i ∈ Finset.range N, D i w)^2)) P :=
    hAES_c.pow 2
  have hInt_sq : Integrable (fun w => ((c * ∑ i ∈ Finset.range N, D i w)^2)) P := by
    apply (integrable_const ((c * (N + 1))^2)).mono' hAES_sq
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : (∑ i ∈ Finset.range N, D i w) ≤ (N : Real) := by
      calc ∑ i ∈ Finset.range N, D i w
          ≤ ∑ _i ∈ Finset.range N, (1:Real) :=
            Finset.sum_le_sum (fun i _ => hD1 i w)
        _ = (N : Real) := by simp
    have hnn : 0 ≤ (∑ i ∈ Finset.range N, D i w) :=
      Finset.sum_nonneg (fun i _ => hD0 i w)
    have h1 : (0:Real) ≤ c * (∑ i ∈ Finset.range N, D i w) :=
      mul_nonneg hc0 hnn
    have h2 : c * (∑ i ∈ Finset.range N, D i w) ≤ c * ((N:Real)+1) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      linarith [hle]
    exact pow_le_pow_left₀ h1 h2 2
  have hInt_w : Integrable (fun w => c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * D i w))) P := by
    apply Integrable.const_mul
    apply MeasureTheory.integrable_finsetSum (Finset.range N)
    intro i _
    exact (hInt i).const_mul _
  have hmono := integral_mono hInt_sq hInt_w (fun w => hpt w)
  have hmul : (∫ w, (c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * D i w))) ∂P)
      = c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * a ^ i)) := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range N)
      (fun i _ => ((hInt i).const_mul _))]
    apply congrArg
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, hExp i]
  have ha_norm : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ha0]
    exact ha1
  have hsum_a : Summable (fun i : Nat => a ^ i) :=
    summable_geometric_of_lt_one ha0 ha1
  have hsum_ia : Summable (fun i : Nat => (i:Real) * a ^ i) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := Real) 1 ha_norm
    simpa using h
  have hsumm : Summable (fun i : Nat => ((2*(i:Real)+1) * a ^ i)) := by
    have h2 : Summable (fun i : Nat => (2:Real) * ((i:Real) * a ^ i)) :=
      hsum_ia.mul_left 2
    have heq : (fun i : Nat => ((2*(i:Real)+1) * a ^ i))
        = (fun i : Nat => 2 * ((i:Real) * a ^ i) + a ^ i) := by
      funext i; ring
    rw [heq]
    exact h2.add hsum_a
  have hsum_le : (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * a ^ i))
      ≤ (1 + a) / (1 - a) ^ 2 := by
    have htsum := Kyprianou.Ch06.WorkerC1.geometricTsumTwoMulAdd a ha0 ha1
    have hle := hsumm.sum_le_tsum (Finset.range N)
      (fun i _ => by positivity)
    rwa [htsum] at hle
  have h1ane : (1 - a) ≠ 0 := by linarith [ha1]
  have hc2 : c ^ 2 * ((1 + a) / (1 - a)^2) = 1 + a := by
    rw [hc]
    field_simp
  calc (∫ w, ((c * ∑ i ∈ Finset.range N, D i w)^2) ∂P)
      ≤ (∫ w, (c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * D i w))) ∂P) := hmono
    _ = c ^ 2 * (∑ i ∈ Finset.range N, ((2*(i:Real)+1) * a ^ i)) := hmul
    _ ≤ c ^ 2 * ((1 + a) / (1 - a)^2) := by
        apply mul_le_mul_of_nonneg_left hsum_le (sq_nonneg c)
    _ = 1 + a := hc2
