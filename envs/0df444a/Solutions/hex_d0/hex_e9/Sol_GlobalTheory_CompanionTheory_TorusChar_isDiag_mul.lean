-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.isDiag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:22.429309+00:00
-- url     : https://prove2.me/submissions/a285bea9-052a-4213-81b5-ebd78ee68cd4

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
import Theorems.hex_0f.hex_2b.Thm_GlobalTheory_CompanionTheory_TorusChar_exists_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution {n : ℕ} {g k : GL (Fin n) L} (h : IsDiagM g) (h' : IsDiagM k) : IsDiagM (g * k) := by
  intro i j hij
  rw [Units.val_mul, exists_diag h, exists_diag h', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_ne _ hij]
end GlobalTheory.CompanionTheory.TorusChar
