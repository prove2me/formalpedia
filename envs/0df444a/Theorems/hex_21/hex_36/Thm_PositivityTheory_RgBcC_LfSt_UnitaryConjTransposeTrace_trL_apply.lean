-- Prove2me | Theorems.hex_21.hex_36.Thm_PositivityTheory_RgBcC_LfSt_UnitaryConjTransposeTrace_trL_apply
-- name    : PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace.trL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:20.808051+00:00
-- url     : https://prove2.me/theorems/2136afc7-ec8b-5ebd-a249-a5fe012879df
-- title:
--   Unitary Conj Transpose Trace: tr L apply
-- statement:
--   The Unitary Conj Transpose Trace construction uses the tr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ConjTransposeMemGLs.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ConjTransposeMemGLs.lean#L49-L50

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompactStatement
import Definitions.hex_90.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructureStatement
import Definitions.hex_bc.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ConjTransposeMemGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace.trL_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : V →L[ℂ] V) :
    trL V A = LinearMap.trace ℂ V (A : V →ₗ[ℂ] V) := by sorry
