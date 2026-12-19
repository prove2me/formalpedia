-- Prove2me | solution 1 for CVQKD.Discrete.field_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:57.587068+00:00
-- url     : https://prove2.me/submissions/d69ad9f8-ec11-49a4-9411-85852af609ba

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem solution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    {d t : ℝ} (hd : (∫ z, ‖f z - g z‖ ∂μ) ≤ d) (ht : (∫ z, ‖g z - h z‖ ∂μ) ≤ t) :
    (∫ z, ‖f z - h z‖ ∂μ) ≤ d+t := by
  have hfg : Integrable (fun z => ‖f z - g z‖) μ := (hf.sub hg).norm
  have hgh : Integrable (fun z => ‖g z - h z‖) μ := (hg.sub hh).norm
  refine le_trans ?_ (add_le_add hd ht)
  rw [← integral_add hfg hgh]
  exact integral_mono ((hf.sub hh).norm) (hfg.add hgh) (fun z => norm_sub_le_norm_sub_add_norm_sub
    (f z) (g z) (h z))
