-- Prove2me | solution 1 for Chemotaxis.Paper1.paper1_Lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:47:17.071048+00:00
-- url     : https://prove2.me/submissions/b80be7ab-bf01-4d55-abe9-50bc438031f8

import Mathlib
import Theorems.hex_4b.hex_e2.Thm_Chemotaxis_Paper1_Lemma_5_3_holds

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis

theorem solution : Lemma_5_3 :=
  Lemma_5_3.holds
