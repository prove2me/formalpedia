-- Prove2me | Theorems.hex_26.hex_91.Thm_Liu2026_hq_mul
-- name    : Liu2026.hq_mul
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:10:28.314484+00:00
-- url     : https://prove2.me/theorems/2691428a-72f4-5fb2-af9b-7d4f98ae68a3
-- title:
--   Lemma 4(a): H is closed under products
-- statement:
--   The product of two quaternion matrices is a quaternion matrix.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(a)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem hq_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Hq) (hh : h ∈ Hq) : g * h ∈ Hq := by
  sorry

end Liu2026
