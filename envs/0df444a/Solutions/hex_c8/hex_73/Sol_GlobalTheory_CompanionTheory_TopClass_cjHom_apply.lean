-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TopClass.cjHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:57.874229+00:00
-- url     : https://prove2.me/submissions/acb8e4bb-3878-4acf-9c43-96ecf5e4e7ed

import Mathlib
import Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopClass
open PositivityTheory.RgTw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.TopClass
theorem _root_.solution (U : Mat n) (hU : IsUnit U.det) (X : Mat n) : cjHom U hU X = U⁻¹ * X * U := rfl
end GlobalTheory.CompanionTheory.TopClass
