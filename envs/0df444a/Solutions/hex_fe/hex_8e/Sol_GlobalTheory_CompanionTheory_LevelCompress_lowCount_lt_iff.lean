-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelCompress.lowCount_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:23.863167+00:00
-- url     : https://prove2.me/submissions/e3ab23ca-501e-4a83-b96d-cf64736b1bea

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_le_of_le
import Theorems.hex_79.hex_c4.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_lt_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelCompress
open PositivityTheory.RgBcC.RealD
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LevelCompress
theorem _root_.solution {lev : Fin n → ℕ} {a b : Fin n} :
    lowCount lev a < lowCount lev b ↔ lev a < lev b := by
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 (lowCount_le_of_le (not_lt.1 h')))
  · exact lowCount_lt_of_lt
end GlobalTheory.CompanionTheory.LevelCompress
