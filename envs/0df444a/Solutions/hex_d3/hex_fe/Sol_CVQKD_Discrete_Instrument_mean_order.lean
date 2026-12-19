-- Prove2me | solution 1 for CVQKD.Discrete.Instrument.mean_order
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:56.990771+00:00
-- url     : https://prove2.me/submissions/5d38d485-fe81-4c05-9db3-5c39ce672e21

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_1d.hex_d3.Thm_CVQKD_Discrete_Instrument_diagonal_roots
import Theorems.hex_89.hex_d8.Thm_CVQKD_Discrete_coherent_test
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem evalReal_mono (x : H) {T S : HermitianTC H} (h : operator T ≤ operator S) :
    evalReal x T ≤ evalReal x S := by
  have hh := positive_diagonal_nonneg ((operator_le_iff_positive_sub _ _).mp h) x
  rw [map_sub,sub_apply,inner_sub_right,Complex.sub_re] at hh
  exact sub_nonneg.mp hh

private theorem positive_of_unit (T : HermitianTC H) (h : ∀ x : H, ‖x‖ = 1 → 0 ≤ evalReal x T) :
    Positive T := by
  have hs : IsSelfAdjoint (operator T) := operator_adjoint T
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp hs,fun x => ?_⟩
  change 0 ≤ (inner ℂ (operator T x) x).re
  rw [show inner ℂ (operator T x) x = inner ℂ x (operator T x) from
    (isSelfAdjoint_iff_isSymmetric.mp hs) x x]
  by_cases hx : x = 0
  · simp [hx]
  let a := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hh := h ((a:ℂ) • x) (by simp [norm_smul,a,hx])
  rw [evalReal,map_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hh ha) ha

private theorem unit_order (T S : HermitianTC H) (h : ∀ x : H, ‖x‖ = 1 → evalReal x T ≤ evalReal x S) :
    operator T ≤ operator S := by
  rw [operator_le_iff_positive_sub]
  apply positive_of_unit
  intro x hx
  rw [evalReal,map_sub,sub_apply,inner_sub_right,Complex.sub_re]
  exact sub_nonneg.mpr (h x hx)

variable {b : X → ℂ} {v : J → X → H}

private theorem test_average (hb : MemLp b 2 μ) (hv : ∀ j, MemLp (v j) 2 μ)
    (W : J → H →L[ℂ] H) {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c) :
    ∑ j, ‖W j (∫ t, b t • v j t ∂μ)‖^2 ≤
      c * ∫ t, ∑ j, ‖W j (v j t)‖^2 ∂μ := by
  have hi (j : J) (_ : j ∈ Finset.univ) : Integrable (fun t => ‖W j (v j t)‖^2) μ := by
    have h := (W j).comp_memLp' (hv j)
    exact (memLp_two_iff_integrable_sq_norm h.1).mp h
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => coherent_test hb (hv j) (W j) hc)
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {b : X → ℂ} {v : J → X → H}
open CVQKD.Discrete.Instrument

theorem solution [Fintype I] [SeparableSpace E]
    (D : Instrument H J E) (w : I → J → X → H)
    (hb : MemLp b 2 μ) (hw : ∀ i j, MemLp (w i j) 2 μ)
    {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c)
    {g : X → HermitianTC E} (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t))
    (h : ∀ᵐ t ∂μ, operator (∑ i, D.emit (fun j => w i j t)) ≤ operator (g t)) :
    operator (∑ i, D.emit (coherentArray μ b (w i))) ≤ c • operator (densityIntegral g μ) := by
  rw [← map_smul]
  apply unit_order
  intro x hx
  obtain ⟨W,hW⟩ := D.diagonal_roots hx
  have hh (a : J → H) : evalReal x (D.emit a) = ∑ j, ‖W j (a j)‖^2 := hW a
  rw [evalReal_sum,evalReal_smul,evalReal_density x hi hp]
  simp_rw [hh]
  have hsum : ∀ i ∈ Finset.univ,
      Integrable (fun t => ∑ j, ‖W j (w i j t)‖^2) μ := fun i _ => test_integrable (hw i) W
  refine le_trans (Finset.sum_le_sum fun i _ => test_average hb (hw i) W hc) ?_
  rw [← Finset.mul_sum,← integral_finsetSum _ hsum]
  have hc' : 0 ≤ c := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc
  apply mul_le_mul_of_nonneg_left _ hc'
  refine integral_mono_ae (integrable_finsetSum _ hsum) (integrable_diagonal hi x) ?_
  filter_upwards [h] with t ht
  have hd := evalReal_mono x ht
  rw [evalReal_sum] at hd
  simp only [hh] at hd
  exact hd
