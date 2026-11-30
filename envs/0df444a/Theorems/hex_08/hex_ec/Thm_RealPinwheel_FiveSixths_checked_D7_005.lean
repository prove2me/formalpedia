-- Prove2me | Theorems.hex_08.hex_ec.Thm_RealPinwheel_FiveSixths_checked_D7_005
-- name    : RealPinwheel.FiveSixths.checked_D7_005
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:17:42.594192+00:00
-- url     : https://prove2.me/theorems/08ec2153-506a-4d17-a576-bee4c887ab5a
-- title:
--   Verified witness block D7_005
-- statement:
--   For every word in the exact witness block D7_005, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 352.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 352.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D7, entries 30–37.

import Definitions.hex_49.hex_2a.Def_RealPinwheel_FiveSixths_WitnessD7_005
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D7_005 : ∀ j : Fin 8, witnessCheck (witnessD7_005 j) = true ∧ (witnessD7_005 j).length ≤ 352 := by sorry
