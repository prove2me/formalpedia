-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.tZero_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:47.996883+00:00
-- url     : https://prove2.me/submissions/b70bd988-b3bf-41ad-a74e-42316a48273e

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (lev : Fin n → ℕ) : tZero lev ⊆ prs n := Finset.filter_subset _ _
end GlobalTheory.CompanionTheory.CoefId.Unique
