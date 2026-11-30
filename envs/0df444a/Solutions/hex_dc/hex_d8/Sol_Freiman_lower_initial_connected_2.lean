-- Prove2me | solution 2 for Freiman.lower_initial_connected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-11T08:34:57.271667+00:00
-- url     : https://prove2.me/submissions/a571ca09-ebdb-43fa-af8a-27cd77c14523

import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Theorems.hex_c2.hex_68.Thm_Freiman_lower_initial_gluing
import Theorems.hex_b4.hex_c1.Thm_Freiman_lower_initial_seams
import Theorems.hex_d2.hex_2b.Thm_Freiman_lower_initial_limits
import Theorems.hex_99.hex_78.Thm_Freiman_lower_fixed_union_connected
import Theorems.hex_59.hex_29.Thm_Freiman_lower_fixed_family_overlap

open Freiman

open scoped BigOperators

-- `lower_initial_gluing` is the gluing lemma: given the seam package, the limit package,
-- connectedness of the fixed-root union, and the family overlap, `lowerInitialSet` is
-- preconnected. Each of the four inputs is an existing node, so connectedness follows by
-- one application.
theorem solution : IsPreconnected lowerInitialSet :=
  lower_initial_gluing lower_initial_seams lower_initial_limits
    lower_fixed_union_connected lower_fixed_family_overlap
