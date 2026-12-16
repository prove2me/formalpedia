-- Prove2me | solution 1 for Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:58:44.671897+00:00
-- url     : https://prove2.me/submissions/3aa62c0c-c6ff-41e4-8ed2-0577eb7955c5

import Definitions.hex_55.hex_0a.Def_Chemotaxis_Paper3_IntervalDomainTheorem21CorrectedPersistence
import Mathlib
import Theorems.hex_0b.hex_0f.Thm_Chemotaxis_Paper3_Theorem_2_1_part1_corrected_intervalDomainM
import Theorems.hex_14.hex_fa.Thm_Chemotaxis_Paper3_Theorem_2_1_part2_intervalDomainM
import Theorems.hex_ff.hex_30.Thm_Chemotaxis_Paper3_Theorem_2_1_part3_intervalDomainM
import Theorems.hex_c9.hex_32.Thm_Chemotaxis_Paper3_Theorem_2_1_part4_intervalDomainM_physicalMass

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain

theorem solution
    (p : CM2Params) :
    Theorem_2_1_corrected intervalDomainM p
      (intervalDomainMPhysicalPart4Constants p) := by
  exact
    ⟨Theorem_2_1_part1_corrected_intervalDomainM p,
      Theorem_2_1_part2_intervalDomainM p,
      Theorem_2_1_part3_intervalDomainM p,
      Theorem_2_1_part4_intervalDomainM_physicalMass p⟩
