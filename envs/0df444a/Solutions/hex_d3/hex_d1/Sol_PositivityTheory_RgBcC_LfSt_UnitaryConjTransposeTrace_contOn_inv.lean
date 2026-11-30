-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace.contOn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:58:58.649033+00:00
-- url     : https://prove2.me/submissions/4d752c5b-2760-464a-bc7a-43475f26854e

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompactStatement
import Definitions.hex_90.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructureStatement
import Definitions.hex_bc.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ConjTransposeMemGLs
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul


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
namespace PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
theorem _root_.solution : ContinuousOn (fun y : Mat n => y⁻¹) (GLs n) := by
  have h : ∀ y ∈ GLs n, y⁻¹ = (y.det)⁻¹ • y.adjugate := fun y _ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ h
  exact ContinuousOn.smul ((continuous_id.matrix_det).continuousOn.inv₀ fun y hy => hy)
    (continuous_id.matrix_adjugate).continuousOn
end PositivityTheory.RgBcC.LfSt.UnitaryConjTransposeTrace
