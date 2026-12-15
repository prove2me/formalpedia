-- Prove2me | Theorems.hex_32.hex_e3.Thm_CJLT2026_Phi_footnote
-- name    : CJLT2026.Phi_footnote
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T19:23:24.098272+00:00
-- url     : https://prove2.me/theorems/32e34f76-cfaa-5d0b-b17a-86ca69660fa5
-- title:
--   Footnote: equality on [e^{-2}, 1]
-- statement:
--   For y in [e^{-2}, 1], Phi(y) + 2 y sqrt(-PhiDeriv(y)) = y.
-- source:
--   Z. Chen, Y. Jin, P. Lu and Z. G. Tang, The Price of Anarchy for First-Price Auctions: A Short Proof of the 1 - 1/e^2 Lower Bound, arXiv:2612.20236 (2026), Footnote in the proof of Lemma 2

import Definitions.hex_92.hex_67.Def_CJLT2026_Defs
import Mathlib

namespace CJLT2026

open Real MeasureTheory

theorem Phi_footnote (y : ℝ) (hy : y ∈ Set.Icc (exp (-2)) 1) :
    Phi y + 2 * y * sqrt (-PhiDeriv y) = y := by
  sorry

end CJLT2026
