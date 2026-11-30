-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeSecondWeights.lt_of_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:29:49.128179+00:00
-- url     : https://prove2.me/submissions/a09386a2-1f8d-48cd-b9d2-1501cabd556c

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConeSecondWeights
theorem _root_.solution {lam : Fin n → ℤ} {lev : Fin n → ℕ} (hlev : IsLev lam lev) {a b : Fin n}
    (h : lev a < lev b) : a < b := by
  by_contra hn
  exact absurd (hlev.1 (not_lt.1 hn)) (not_le.2 h)
end GlobalTheory.CompanionTheory.ConeSecondWeights
