-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.rk_lt_of_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:57.323679+00:00
-- url     : https://prove2.me/submissions/3eef5a16-57a0-408e-bb48-c403df7aa350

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
theorem _root_.solution {lev : Fin n → ℕ} {a b : Fin n} (h : lev a < lev b) :
    rk lev b < rk lev a := by
  simp only [rk]
  have ha : (0 : ℤ) ≤ ((a : ℕ) : ℤ) := by positivity
  have hb : ((b : ℕ) : ℤ) < n := by exact_mod_cast b.2
  have h' : (lev a : ℤ) + 1 ≤ lev b := by exact_mod_cast h
  have hn : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h' hn]
end GlobalTheory.CompanionTheory.CoefId.Unique
