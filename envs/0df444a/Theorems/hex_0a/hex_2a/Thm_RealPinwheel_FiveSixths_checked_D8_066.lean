-- Prove2me | Theorems.hex_0a.hex_2a.Thm_RealPinwheel_FiveSixths_checked_D8_066
-- name    : RealPinwheel.FiveSixths.checked_D8_066
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T05:06:13.087211+00:00
-- url     : https://prove2.me/theorems/0a2aa42e-19ee-4b67-83cf-ab12b3068f55
-- title:
--   Verified witness block D8_066
-- statement:
--   For every word in the exact witness block D8_066, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 336–343.

import Definitions.hex_e0.hex_fc.Def_RealPinwheel_FiveSixths_WitnessD8_066
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_066 : ∀ j : Fin 8, witnessCheck (witnessD8_066 j) = true ∧ (witnessD8_066 j).length ≤ 608 := by sorry
