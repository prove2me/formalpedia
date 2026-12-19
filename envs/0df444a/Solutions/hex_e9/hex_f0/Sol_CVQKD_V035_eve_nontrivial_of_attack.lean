-- Prove2me | solution 1 for CVQKD.V035.eve_nontrivial_of_attack
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:06.718865+00:00
-- url     : https://prove2.me/submissions/025a5a56-dd93-4a7a-afa0-3c59a8550b83

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_14.hex_3d.Thm_CVQKD_SecondSimplification_mixedPMDensity_trace_traceLimit

noncomputable section

/-! A CPTP attack with a normalised source already forces Eve's output space
to be nonzero. This discharges the auxiliary Nontrivial instance used by the
purification construction instead of restricting the final attack theorem. -/
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.SecondSimplification

theorem solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (n : ℕ) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
    (attack : CVQKD.Channels.BlockChannel n E) : Nontrivial E := by
  classical
  by_contra hn
  have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hn
  have hz (xy : Records n) : CVQKD.Channels.mixedPMDensity n sourceParameter attack xy = 0 := by
    apply operator_injective
    ext x
    exact Subsingleton.elim _ _
  have h := mixedPMDensity_trace_traceLimit n sourceParameter attack
  simp [hz, realTrace] at h
