-- Prove2me | solution 1 for CVQKD.Discrete.Tests.radial_covariance_security
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:52:30.940606+00:00
-- url     : https://prove2.me/submissions/71b39d5c-ec2f-4262-b17d-8c05306aa5e9

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_6d.hex_70.Def_CVQKD_Discrete_Refined_Coupling
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_7c.hex_1f.Thm_CVQKD_Discrete_CovarianceTest_check
import Theorems.hex_5c.hex_a9.Thm_CVQKD_Discrete_Tests_extract_from_cells
import Theorems.hex_a3.hex_20.Thm_CVQKD_Discrete_Tests_radial_witness
import Theorems.hex_fc.hex_1a.Thm_CVQKD_Discrete_eve_nontrivial
import Theorems.hex_42.hex_9e.Thm_CVQKD_Discrete_radialFactor_pos
import Theorems.hex_9f.hex_b2.Thm_CVQKD_Discrete_sampling_ne_zero
import Theorems.hex_20.hex_1a.Thm_CVQKD_Discrete_security_of_jointError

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

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

private theorem Tests.radial_filter_security [Nonempty Key] (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hj : 0 < j) (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : FilterTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (radialFactor n K j η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    DiscreteSecurity C N D P.score w hw tag p h
      (((2 : ℝ)^r)⁻¹ + P.radialLoss K j η u v δ + ε/2) := by
  let : Nontrivial E := eve_nontrivial C N
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := (‖x‖⁻¹ : ℝ) • x
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hx]
  obtain ⟨f,hi,hq,hm,hc,hdist⟩ := P.radial_witness N e he hn D.blocks q hj h0 h1 herr
    u v hR hd hcost
  exact security_of_jointError C N D P.score w hw tag p hp h
    (P.extract_from_cells N D (radialFactor_pos hn hj h0 h1 herr hR (sampling_ne_zero C M))
      hi hq hm hc hdist w hw tag hv p hp h hh (fun _ : Unit => 0) ell r hkey htag hε hlen)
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
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}
open CVQKD.Discrete.Tests

theorem solution [Nonempty Key] (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hj : 0 < j) (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : CovarianceTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (radialFactor n K j η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    DiscreteSecurity C N D P.score w hw tag p h
      (((2 : ℝ)^r)⁻¹ + P.radialLoss K j η u v δ + ε/2) :=
  P.radial_filter_security N D hn h0 h1 hj herr u v hR hd hcost.check
    w hw tag hv p hp h hh ell r hkey htag hε hlen
