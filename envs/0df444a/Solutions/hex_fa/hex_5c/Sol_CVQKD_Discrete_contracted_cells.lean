-- Prove2me | solution 1 for CVQKD.Discrete.contracted_cells
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:50:13.6309+00:00
-- url     : https://prove2.me/submissions/38481c01-40b6-4555-a626-25d789e5679a

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bf.hex_3e.Thm_CVQKD_Discrete_capped_positive
import Theorems.hex_f6.hex_fc.Thm_CVQKD_Discrete_capped_word
import Theorems.hex_ca.hex_41.Thm_CVQKD_Discrete_contracted_facts
import Theorems.hex_31.hex_49.Thm_CVQKD_Discrete_contracted_mixture
import Theorems.hex_61.hex_26.Thm_CVQKD_Discrete_gaussian_cells
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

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
open MeasureTheory.Measure CVQKD.Parallel.Reconciliation
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
variable {c : ℝ} (hn : 4 ≤ n) {η δ R : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (hR : 0 < R)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
  {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η))
  (hc : (∫ x, ‖b x‖^2 ∂normalizedMeasure n η) ≤ c)
  {G : Set ParameterMatrix} (hg : MeasurableSet G)
include hn h0 h1 hmB hB hR hb hc hg

theorem solution [SeparableSpace E] (hn' : 4 ∣ n) (q : Quantization)
    (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b
      (G.indicator (contractWave B (filteredWave n R)))) (sampleMeasure n m)) :
    CellBound hn' q (capped (sampleMeasure n m) (averagedField T L D U
      (normalizedMeasure n η) b (G.indicator (contractWave B (filteredWave n R))))) (c * filterConstant n L R) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  obtain ⟨hm,hp,ht,hs⟩ := contracted_facts hn h0 h1 D B hmB hB
  refine gaussian_cells hn' q CVQKD.Integration.actual_covariance_measurable.2.1
    hs hm hp ht (capped_integrable hi)
    (Eventually.of_forall (capped_positive _ (fun _ => D.emit_positive _))) _ ?_
  filter_upwards [contracted_mixture hn h0 h1 D B hmB hB T L U hg hb hc hR] with y hy
  exact (capped_word (fun _ => D.emit_positive _) y).trans hy
