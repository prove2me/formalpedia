-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinAlg.transpose_fromCols_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:41:26.206838+00:00
-- url     : https://prove2.me/submissions/7ec8d2a3-cf4f-45e3-b50b-d52dc8aaec1f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_68.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoBasesComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinAlg
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinAlg
theorem _root_.solution {ι κ : Type} (f : ι → Fin n → K) (g : κ → Fin n → K) :
    (fromCols (of f)ᵀ (of g)ᵀ)ᵀ = of (Sum.elim f g) := by
  ext i j
  rcases i with i | i <;> rfl
end GlobalTheory.CompanionTheory.LinAlg
