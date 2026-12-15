-- Prove2me | Theorems.hex_01.hex_5f.Thm_HuoTam2026_scalar_example
-- name    : HuoTam2026.scalar_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T17:17:34.178155+00:00
-- url     : https://prove2.me/theorems/015f8321-28ba-5527-9d0f-6c4feda6014e
-- title:
--   Section 1 example: R = 14/25 < 1/sqrt 3, so the lower bound fails
-- statement:
--   For z_1 = -1/2, z_2 = 0, w = (1/2, 1/2): R = 14/25, e^{-L} = 1/sqrt 3 > R, Q = 1/15 and e^{-L} det(I-Q) = 14/(15 sqrt 3).
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Section 1 and after Corollary 3.3

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem scalar_example :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Z : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![!![-1 / 2], !![0]]
    WeightedFamily w Z ∧ ratioR w Z = 14 / 25 ∧ Real.exp (-avgPhi w Z) = 1 / Real.sqrt 3 ∧
      ratioR w Z < Real.exp (-avgPhi w Z) ∧ termE w Z = 1 / 15 ∧
      Real.exp (-avgPhi w Z) * detIQ w Z = 14 / (15 * Real.sqrt 3) := by
  sorry

end HuoTam2026
