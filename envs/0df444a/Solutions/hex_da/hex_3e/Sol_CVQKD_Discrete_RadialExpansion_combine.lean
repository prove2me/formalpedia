-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.combine
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:37.008131+00:00
-- url     : https://prove2.me/submissions/a42fd0f1-74e1-4795-9194-24f6898a7f71

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos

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

private theorem partition_sqrt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (a*x) + Real.sqrt (b*y) ≤ Real.sqrt ((a+b)*(x+y)) := by
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb,Real.sqrt_mul (add_nonneg ha hb)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have he : a+b = (Real.sqrt a)^2 + (Real.sqrt b)^2 := by
    rw [Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hf : x+y = (Real.sqrt x)^2 + (Real.sqrt y)^2 := by
    rw [Real.sq_sqrt hx,Real.sq_sqrt hy]
  rw [he,hf]
  nlinarith only [sq_nonneg (Real.sqrt a * Real.sqrt y - Real.sqrt b * Real.sqrt x)]

variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}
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
variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hj : 0 < j)
    (h0 : 0 < η) (h1 : η < 1) (u v : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (L : Levels m →L[ℂ] Levels m) {S : Set ParameterMatrix} (hS : MeasurableSet S) :
    Real.sqrt ((j * (Real.exp (-u) + Real.exp (-v))) *
      ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η) +
    Real.sqrt (keptCost n η g Sᶜ * (frameConstant n L * δ)) ≤
      Real.sqrt (radialError n K j η u v δ L) := by
  have ht := normalizingMass_pos n hn h0 h1
  have ha : 0 ≤ (j:ℝ) * (Real.exp (-u) + Real.exp (-v)) := by positivity
  have hb : 0 ≤ normalizingMass n η * (frameConstant n L * δ) := by
    unfold frameConstant
    positivity
  have hx (G : Set ParameterMatrix) :
      0 ≤ ∫ Λ in G, radialEnergy g Λ ∂truncatedMeasure n η :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [keptCost,mul_right_comm (normalizingMass n η)]
  refine (partition_sqrt ha hb (hx S) (hx Sᶜ)).trans (Real.sqrt_le_sqrt ?_)
  rw [integral_add_compl hS h.energy]
  refine (mul_le_mul_of_nonneg_left h.cost (add_nonneg ha hb)).trans_eq ?_
  have hjr : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  unfold radialError radialBudget
  rw [add_mul,← mul_div_assoc,mul_one,mul_div_mul_left _ _ hjr]
  ring
