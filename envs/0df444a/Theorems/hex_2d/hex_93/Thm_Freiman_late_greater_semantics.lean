-- Prove2me | Theorems.hex_2d.hex_93.Thm_Freiman_late_greater_semantics
-- name    : Freiman.late_greater_semantics
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T13:56:49.098389+00:00
-- url     : https://prove2.me/theorems/2d9348a1-8f6a-4271-83d6-4839743fdae1
-- title:
--   Freiman late: late greater semantics
-- statement:
--   Exact real semantics of the source weak and strict endpoint comparisons.
-- source:
--   Freiman report, §15, printed source pages 140–144; active lower_140_144.tex and Appendix Complete finite certificates for printed pages 140–144 (late_certificates.tex); exact late_readable_certificates.json with both original cover_*_certificate.json trees.

import Definitions.hex_a8.hex_cb.Def_Freiman_lateGeometry
import Mathlib.Tactic

set_option maxRecDepth 8000
set_option maxHeartbeats 0

open Freiman

theorem Freiman.late_greater_semantics : lateGreaterLaw := by
  sorry
