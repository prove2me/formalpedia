-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.lg_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:07.899048+00:00
-- url     : https://prove2.me/submissions/ff341267-6533-4e1b-a1fe-4d3e24dce14a

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
import Theorems.hex_55.hex_b4.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_hs_cT
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate NNReal ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_19
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_21
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_23
attribute [local instance] PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure._p2m_local_instance_4470342760_26
namespace PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
theorem _root_.solution {y : Mat n} (hy : y ∈ GLs n) : lg yᴴ = lg y := by
  rw [GlobalTheory.CompanionTheory.LengthGL.lg_eq, GlobalTheory.CompanionTheory.LengthGL.lg_eq, hs_cT, ← Matrix.conjTranspose_nonsing_inv, hs_cT]
end PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure
