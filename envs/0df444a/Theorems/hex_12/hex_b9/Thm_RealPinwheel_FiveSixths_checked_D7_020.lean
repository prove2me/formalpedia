-- Prove2me | Theorems.hex_12.hex_b9.Thm_RealPinwheel_FiveSixths_checked_D7_020
-- name    : RealPinwheel.FiveSixths.checked_D7_020
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:27:37.302697+00:00
-- url     : https://prove2.me/theorems/12b9a1ed-567b-4c76-b5b1-79f26520e106
-- title:
--   Verified witness block D7_020
-- statement:
--   For every word in the exact witness block D7_020, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 352.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 352.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D7, entries 197–211.

import Definitions.hex_d8.hex_c5.Def_RealPinwheel_FiveSixths_WitnessD7_020
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D7_020 : ∀ j : Fin 15, witnessCheck (witnessD7_020 j) = true ∧ (witnessD7_020 j).length ≤ 352 := by sorry
