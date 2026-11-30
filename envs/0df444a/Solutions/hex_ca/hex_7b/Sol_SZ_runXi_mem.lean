-- Prove2me | solution 1 for SZ.runXi_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:25:21.385794+00:00
-- url     : https://prove2.me/submissions/7df5ffef-4c2a-40b7-8506-dad7d86ed8d0

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
import Theorems.hex_46.hex_d1.Thm_SZ_isDigits_run_fst
import Theorems.hex_0c.hex_20.Thm_SZ_digitReal_le_one
import Theorems.hex_f6.hex_d0.Thm_SZ_digitReal_nonneg


set_option autoImplicit false
open SZ
open Filter Topology
namespace SZ
theorem _root_.solution {s₀ : ℤ × ℤ} {d : ℕ → ℤ × ℤ} (hrun : IsRun s₀ d) :
    4 / 3 ≤ runXi d ∧ runXi d ≤ 5 / 3 := by
  have h0 := digitReal_nonneg (isDigits_run_fst hrun)
  have h1 := digitReal_le_one (isDigits_run_fst hrun)
  constructor <;> · rw [runXi]; linarith
end SZ
