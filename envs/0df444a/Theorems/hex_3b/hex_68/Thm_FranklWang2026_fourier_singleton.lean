-- Prove2me | Theorems.hex_3b.hex_68.Thm_FranklWang2026_fourier_singleton
-- name    : FranklWang2026.fourier_singleton
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:54:52.854384+00:00
-- url     : https://prove2.me/theorems/3b68f218-e760-5806-a28c-904f6926c3f7
-- title:
--   The singleton Fourier coefficients
-- statement:
--   f^({i}) = (|F| - 2 deg(i)) / 2^n.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Section 3

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem fourier_singleton {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (i : α) :
    fourier F {i} = ((F.card : ℝ) - 2 * deg F i) / 2 ^ Fintype.card α := by sorry

end FranklWang2026
