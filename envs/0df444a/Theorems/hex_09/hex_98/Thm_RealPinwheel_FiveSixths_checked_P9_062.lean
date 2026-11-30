-- Prove2me | Theorems.hex_09.hex_98.Thm_RealPinwheel_FiveSixths_checked_P9_062
-- name    : RealPinwheel.FiveSixths.checked_P9_062
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T05:41:36.686321+00:00
-- url     : https://prove2.me/theorems/0998f0b3-94dd-4c19-9854-f3697160fe2b
-- title:
--   Verified witness block P9_062
-- statement:
--   For every word in the exact witness block P9_062, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 236–241.

import Definitions.hex_cb.hex_d4.Def_RealPinwheel_FiveSixths_WitnessP9_062
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_062 : ∀ j : Fin 6, witnessCheck (witnessP9_062 j) = true ∧ (witnessP9_062 j).length ≤ 1800 := by sorry
