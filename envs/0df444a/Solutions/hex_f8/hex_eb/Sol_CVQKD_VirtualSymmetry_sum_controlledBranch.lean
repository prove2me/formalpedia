-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.sum_controlledBranch
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:38.055844+00:00
-- url     : https://prove2.me/submissions/95cf402b-b455-4bba-9adf-d4440cfabba1

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Theorems.hex_3e.hex_31.Thm_CVQKD_TraceClass_HermitianTC_diagonalAssembly_of_flagDiagonal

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

theorem solution
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T))) (T : FiniteReference (I := I)) :
    ∑ j, controlledBranch Φ j T = discardedMap Φ T := by
  rw [← discardFlag_diagonalAssembly]
  simp only [controlledBranch_apply, diagonalAssembly_of_flagDiagonal _ (hc T), discardedMap_apply]
