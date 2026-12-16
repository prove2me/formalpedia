-- Prove2me | solution 1 for Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_neg
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:00:25.974918+00:00
-- url     : https://prove2.me/submissions/50e35f31-706d-4c17-adbf-44b644bfeae8

import Mathlib
import Theorems.hex_82.hex_86.Thm_Chemotaxis_M3Counterexample_minimalSensitivitySecondJet_eq

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem solution :
    minimalSensitivitySecondJet < 0 := by
  rw [minimalSensitivitySecondJet_eq]
  have hnum :
      0 < 6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25 := by
    positivity
  have hneg :
      -(6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25) < 0 := by
    linarith
  exact div_neg_of_neg_of_pos hneg (by positivity)
