-- Prove2me | solution 1 for CVQKD.Discrete.Tests.physical_gap
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:43.439491+00:00
-- url     : https://prove2.me/submissions/96c723da-26b9-4117-bda1-4e54d38c11a4

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_41.Def_CVQKD_Discrete_Projection_Physical
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_ee.hex_77.Thm_CVQKD_Discrete_Tests_actual_integrable
import Theorems.hex_14.hex_94.Thm_CVQKD_Discrete_capped_distance
import Theorems.hex_86.hex_d9.Thm_CVQKD_Discrete_compatible_sandwich
import Theorems.hex_35.hex_a0.Thm_CVQKD_Discrete_dataField_mass
import Theorems.hex_4f.hex_22.Thm_CVQKD_Discrete_integrable_read
import Theorems.hex_b6.hex_a7.Thm_CVQKD_Discrete_mixed_tail
import Theorems.hex_0b.hex_15.Thm_CVQKD_Discrete_output_canonical
import Theorems.hex_03.hex_2b.Thm_CVQKD_Discrete_source_trace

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
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]
open CVQKD.Discrete.Tests

theorem solution (K : ℕ) :
    (∫ z, ‖dataField P.score C M N z -
      capped (sampleMeasure n m) (P.initial N e he K) z‖ ∂sampleMeasure n m) ≤
        2 * Real.sqrt (P.q K) := by
  let ρ := sourceInput C M N
  let x := dataField P.score C M N
  let R : Joint n E →L[ℂ] Joint n E := evePhotonCutoff K
  let Φ := readDensity P.score (samplingMap C M) (E := E)
  let d := fun z => Φ z (sandwichMap (1-R) ρ)
  let y := fun z => Φ z (photonTruncate K ρ)
  let μ := sampleMeasure n m
  have hx : Integrable x μ := P.actual_integrable N
  have hy : Integrable y μ := integrable_read _ _ P.hs P.matrix P.score_disk _
  have hd : Integrable d μ := integrable_read _ _ P.hs P.matrix P.score_disk _
  have ht : totalTrace μ d ≤ P.q K := by
    unfold totalTrace d Φ
    simp_rw [P.energy_eq]
    exact mixed_tail _ _ P.hr P.energy_one P.energy_zero P.energy_disk K
      (source_positive C M N) (source_trace C M N).le
  have hi : sandwichMap (1 : Joint n E →L[ℂ] Joint n E) ρ = ρ := by
    apply operator_injective
    simp [sandwichMap_operator,sandwich]
    rfl
  have hc : ∀ z, Compatible (x z) (y z) (d z) := by
    intro z
    have hh := compatible_sandwich (source_positive C M N) 1 R
    rw [hi] at hh
    exact hh.map (Φ z) (fun _ h => read_positive _ _ z h)
  have heq : P.initial N e he K = y := output_canonical _ _ K (source_positive C M N) e he
  rw [heq]
  have h := capped_distance hx hy hd hc ht
  have hm : totalTrace μ x ≤ 1 := dataField_mass P.score C M N hx
  rw [capped_eq hm] at h
  exact h
