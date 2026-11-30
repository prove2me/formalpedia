-- Prove2me | Theorems.hex_0a.hex_e4.Thm_Freiman_lowerHistory_bindings_0128_0130
-- name    : Freiman.lowerHistory_bindings_0128_0130
-- status  : Proved
-- author  : @tp
-- created : 2026-09-15T15:27:56.369492+00:00
-- url     : https://prove2.me/theorems/0ae40271-8583-4480-b804-418506f780d7
-- title:
--   Lower-history bindings for indices 128–129
-- statement:
--   For each original lower-history path at array index 128 through 129, its recorded alternative count equals the exact source DNF length, every selected record satisfies the original residual, premise and witness binding conditions, and the records cover every required alternative and endpoint branch. This is the restriction of lowerHistory_bindings_0100_0150 to this consecutive index interval.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026); global_selection.tex, lem:global-suffix-targets; history_certificates.tex, app:all-suffix-histories; verification/families/target_selection/verify_suffix_targets_independent.py; certificates/target_selection/all_suffix_histories_printed.json; role: all_suffix_histories_printed.json: paths/records

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman

theorem Freiman.lowerHistory_bindings_0128_0130 : lowerHistoryBindingBatch 128 130 := by sorry
