-- Prove2me | solution 1 for Chemotaxis.Paper1.paper1_Lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:39:07.303283+00:00
-- url     : https://prove2.me/submissions/a8245cdf-fe90-4dd7-871f-3356a378cb22

import Mathlib
import Theorems.hex_20.hex_25.Thm_Chemotaxis_Paper1_lemma_2_5

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis

theorem solution : Lemma_2_5 :=
  Chemotaxis.Paper1.lemma_2_5
