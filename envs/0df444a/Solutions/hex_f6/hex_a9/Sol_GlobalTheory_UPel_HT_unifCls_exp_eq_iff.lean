-- Prove2me | solution 1 for GlobalTheory.UPel.HT.unifCls_exp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:29:45.959946+00:00
-- url     : https://prove2.me/submissions/7268d1dc-ee27-4b8b-99d2-45feb5d40bd9

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
theorem _root_.solution {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) / n) = Complex.exp (-(2 * Real.pi * Complex.I) * (y : ℂ) / n) ↔
      (n : ℤ) ∣ x - y := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    have key : (2 * Real.pi * Complex.I) * (((x:ℂ) - y) + m * n) = 0 := by
      linear_combination (norm := (field_simp; ring)) (-(n:ℂ)) * hm
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h h2
    · refine ⟨-m, ?_⟩
      have : ((x - y + m * n : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      linarith
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have : (x:ℂ) = y + n * c := by exact_mod_cast (by omega : x = y + n*c)
    rw [this]; field_simp; push_cast; ring
