-- Prove2me | Theorems.hex_0a.hex_1c.Thm_PositivityTheory_RgBcC_LfSt_GLSubgroupConjTransposeClosure_diag_unitary
-- name    : PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.diag_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:22:11.156521+00:00
-- url     : https://prove2.me/theorems/0a1cbc4c-f589-5da6-910e-3f7ddcae57b6
-- title:
--   GLSubgroup Conj Transpose Closure: diag unitary
-- statement:
--   The GLSubgroup Conj Transpose Closure construction uses the diag unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/UnitaryMemGLs.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/UnitaryMemGLs.lean#L110-L117

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_8a.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_UnitaryMemGLs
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

theorem PositivityTheory.RgBcC.LfSt.GLSubgroupConjTransposeClosure.diag_unitary {z : Fin n → ℂ} (hz : ∀ a, ‖z a‖ = 1) : diagonal z ∈ Matrix.unitaryGroup (Fin n) ℂ := by sorry
