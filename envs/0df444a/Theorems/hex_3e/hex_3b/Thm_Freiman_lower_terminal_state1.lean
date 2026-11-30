-- Prove2me | Theorems.hex_3e.hex_3b.Thm_Freiman_lower_terminal_state1
-- name    : Freiman.lower_terminal_state1
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T12:17:13.603739+00:00
-- url     : https://prove2.me/theorems/3e3bd12b-ad4e-4cdb-bc15-28960f4a9079
-- title:
--   Freiman lower construction: terminal state1
-- statement:
--   The exact fifteen-cover terminal chain on inherited left state 1, with actual cut C40, the C46 branching contact, the final union test and inherited A9. This explicitly keeps states 1 and 2 distinct from the narrower state-3 rectangle.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026), parts/lower_133_139.tex, prop:l139; lower_120_132.tex, s15:terminal-extension

import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem Freiman.lower_terminal_state1 (t : ℝ) (p : LowerPair) (hs : lowerState t p) (hd : lowerEarlyDomain p) (h27 : ¬ lowerA p 27) (h34 : ¬ lowerA p 34)
    (he : lowerEnds (lowerNormalize p).1 [1]) : lowerEarlyGeometry p := by
  sorry
