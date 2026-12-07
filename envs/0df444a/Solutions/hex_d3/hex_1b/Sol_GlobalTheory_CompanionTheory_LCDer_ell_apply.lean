-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.ell_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:54.735962+00:00
-- url     : https://prove2.me/submissions/abb5091f-99f9-4bb5-a479-764339c2e7b8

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
theorem _root_.solution (M : complexMatrix3) (i j : Fin 3) (m : complexMatrix3) :
    ell M i j m = ((Matrix.of M)⁻¹ * Matrix.of m) i j := rfl
end GlobalTheory.CompanionTheory.LCDer
