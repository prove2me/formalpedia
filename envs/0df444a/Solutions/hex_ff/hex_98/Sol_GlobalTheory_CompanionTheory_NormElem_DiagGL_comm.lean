-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormElem.DiagGL.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:59:09.192026+00:00
-- url     : https://prove2.me/submissions/f02763a3-4dff-474a-90b2-05809a1b665b

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
import Theorems.hex_92.hex_12.Thm_GlobalTheory_CompanionTheory_NormElem_matrix_eq_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormElem
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.NormElem
namespace DiagGL
theorem _root_.solution {g g' : GL (Fin n) F} (h : DiagGL g) (h' : DiagGL g') : g * g' = g' * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, matrix_eq_diagonal h, matrix_eq_diagonal h',
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _
end DiagGL
end GlobalTheory.CompanionTheory.NormElem
