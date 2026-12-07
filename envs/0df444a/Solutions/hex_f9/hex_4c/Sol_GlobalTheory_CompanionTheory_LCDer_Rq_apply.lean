-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.Rq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:10.135865+00:00
-- url     : https://prove2.me/submissions/782a1281-603f-4114-b793-00abc1d31c53

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (M : complexMatrix3) (X : E5) : Rq M X = (Rm M X.1, X.2) := rfl
end GlobalTheory.CompanionTheory.LCDer
