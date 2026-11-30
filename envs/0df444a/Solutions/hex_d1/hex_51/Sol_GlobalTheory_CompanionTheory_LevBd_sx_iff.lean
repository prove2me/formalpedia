-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevBd.sx_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:56:22.233186+00:00
-- url     : https://prove2.me/submissions/ad11295b-46b3-4f27-9342-73aa386030e1

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LevBd
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) (a b : Fin n) : Sx lev a b ↔ lev a < lev b :=
  ⟨fun h => h.2, fun h => ⟨lt_of_not_ge fun hab => absurd (hlev hab) (not_le.2 h), h⟩⟩
end GlobalTheory.CompanionTheory.LevBd
