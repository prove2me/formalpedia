-- Prove2me | Theorems.hex_2f.hex_fe.Thm_APFPaper5_K3_rateFlip_comp_commutes
-- name    : APFPaper5.K3.rateFlip_comp_commutes
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T07:41:21.459652+00:00
-- url     : https://prove2.me/theorems/2ffe1892-f4d2-4e46-af9c-94c7e4d184de
-- title:
--   Rate Flip comp commutes
-- statement:
--   Supporting result: rate Flip comp commutes. It holds for exactly the parameters and hypotheses displayed in the attached formal statement. Generated maps are real-linear, preserve total squared cost, commute with common turns and keep them unseen. A one-plane turn and rateFlip illustrate distinct failures of generated membership. Unit-pair premises are retained for norm preservation. Common-turn invisibility is relative to plainAfterTurn, not universal physical invisibility.
-- source:
--   [{'path': 'Papers/Paper 05 - Quantum Structure - Hilbert Space and Born Rule/Paper_5_Quantum_Structure_Hilbert_Born_Supplement_v7.33.tex', 'locator': '1862-1888,2006-2044'}, {'path': 'source/Theorems/Thm_APFPaper5_K3_built_from_turns.lean', 'sha256': '15f8264d9ccad85d50a21b91a10b5256ab28f26242f67aca7a349d739def10a4', 'line': 145, 'declaration': 'APFPaper5.K3.rateFlip_comp_commutes'}]

import Definitions.hex_5d.hex_2e.Def_APFPaper5_K3_HeldMaps
import Theorems.hex_d4.hex_8f.Thm_APFPaper5_K3_records_of_plainAfterTurn_eq
import Theorems.hex_27.hex_c9.Thm_APFPaper5_K3_plainAfterTurn_eq_iff_records
import Theorems.hex_46.hex_36.Thm_APFPaper5_K3_pair_dichotomy
import Theorems.hex_04.hex_da.Thm_APFPaper5_K3_unseen_dichotomy
import Theorems.hex_4f.hex_d4.Thm_APFPaper5_K3_unseen_of_anticommutes
import Theorems.hex_e8.hex_7e.Thm_APFPaper5_K3_unseen_iff
import Theorems.hex_d9.hex_2d.Thm_APFPaper5_K3_square_commutes_quarter
import Theorems.hex_34.hex_20.Thm_APFPaper5_K3_unseen_of_fixed_by_records
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K3
end APFPaper5.K3
open APFPaper5.K3

theorem APFPaper5.K3.rateFlip_comp_commutes (T : Held2 → Held2) (ha : AnticommutesWithQuarter T) :
    CommutesWithQuarter (fun h => rateFlip (T h)) := by sorry
