-- Prove2me | Theorems.hex_40.hex_cf.Thm_HuoTam2026_phi_jensen
-- name    : HuoTam2026.phi_jensen
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:45:11.200229+00:00
-- url     : https://prove2.me/theorems/40cf0ad4-b555-5ede-9bb9-03a5144fef42
-- title:
--   Phi(W) <= L (open)
-- statement:
--   Phi of the weighted mean is at most the weighted mean of Phi.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Proof of Theorem 2.1, equation (2.5)

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem phi_jensen {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    Phi (wMean w Z) ≤ avgPhi w Z := by
  sorry

end HuoTam2026
