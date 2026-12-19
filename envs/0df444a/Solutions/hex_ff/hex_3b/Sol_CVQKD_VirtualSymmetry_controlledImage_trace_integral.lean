-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.controlledImage_trace_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:33.306697+00:00
-- url     : https://prove2.me/submissions/3cc5f0fb-d391-4f23-8ffe-b8f36612f532

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_83.hex_43.Thm_CVQKD_VirtualSymmetry_integral_discarded_undoFlag_trace

noncomputable section

/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (ht : ∀ T, Positive T → realTrace (Φ T) = realTrace T)
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hf : Integrable f (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) :
    (∫ z, realTrace (controlledImage n U Φ f z) ∂volume.prod volume) =
      ∫ z, realTrace (f z) ∂volume.prod volume := by
  have h := integral_discarded_undoFlag_trace n U (fun j z => controlledBranch Φ j (f z))
    (fun j => traceCLM.integrable_comp ((controlledBranch Φ j).integrable_comp hf))
  change (∫ z, realTrace (controlledImage n U Φ f z) ∂volume.prod volume) = _ at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [flaggedField_trace]
  simp only [controlledBranch_apply, ← realTrace_eq_sum_diagonalBlock, ht (f z) hz]
