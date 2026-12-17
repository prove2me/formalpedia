-- Prove2me | solution 1 for Young.Hybrid.norm_gammaFac_dual_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:20:00.975216+00:00
-- url     : https://prove2.me/submissions/dafa3d68-718d-4b94-b868-eba4ba510ba0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_fe.hex_e0.Thm_Young_Hybrid_norm_gammaFac_le_large
import Mathlib

/-!
# The dual expansion of the pair kernel (Theorem 1.5, stage E)

For `χ` induced by a primitive even `χ* ≠ 1` mod `q`, shifting the pair kernel to `Re s = -ε`,
applying the functional equation and factoring the gcd gives
`K_χ(u) = Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (1/2π) ∫ w̃(s) D(s) (ab)^{s-1} dt`, `s = -ε + it`,
where `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)` (`dual_expand`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### The Euler factor ratio -/











/-! ### `L(2 - 2s, χ₀)` and `γ_{1-s}` -/















/-! ### The dual factor -/







/-! ### The dual expansion -/







end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t u : ℝ, -1 / 2 ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (1 - ((σ : ℂ) + t * I)) u‖ ≤ C * ((1 + |t|) * (1 + |u|)) ^ (1 - 2 * σ) := by
  obtain ⟨C, hC, hb⟩ := norm_gammaFac_le_large (A := 3 / 2) (by norm_num)
  refine ⟨C, hC, fun σ t u h1 h2 ↦ ?_⟩
  have e : 1 - ((σ : ℂ) + t * I) = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  have := hb (1 - σ) (-t) u (by linarith) (by linarith)
  rw [abs_neg] at this
  convert this using 2
  ring
