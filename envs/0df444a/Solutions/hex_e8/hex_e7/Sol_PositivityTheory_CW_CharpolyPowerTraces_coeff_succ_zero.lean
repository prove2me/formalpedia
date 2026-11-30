-- Prove2me | solution 1 for PositivityTheory.CW.CharpolyPowerTraces.coeff_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:38:10.783218+00:00
-- url     : https://prove2.me/submissions/a4ec9680-8e93-486b-800d-29a22fe98450

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_6e.hex_d8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_NilpotentOfPowerTraces
import Theorems.hex_fd.hex_53.Thm_PositivityTheory_CW_CharpolyPowerTraces_coeff_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.CharpolyPowerTraces
open Polynomial
namespace PositivityTheory.CW.CharpolyPowerTraces
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (h : ∀ k, (N ^ (k + 1)).trace = 0) (m : ℕ) : N.charpolyRev.coeff (m + 1) = 0 := by
  have hu : IsUnit ((m : R) + 1) := by
    have : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [this]; exact (IsUnit.mk0 _ (by positivity)).map _
  exact hu.mul_right_eq_zero.mp (coeff_succ N h m)
end PositivityTheory.CW.CharpolyPowerTraces
