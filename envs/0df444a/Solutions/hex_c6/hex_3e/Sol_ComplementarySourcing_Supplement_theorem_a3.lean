-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_a3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:34:57.631782+00:00
-- url     : https://prove2.me/submissions/e52a9374-1d2c-4018-b4e6-d2a1b5ba8818

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_ad.hex_46.Def_ComplementarySourcing_Supplement_FixedPriceM_game
import Definitions.hex_7d.hex_53.Def_ComplementarySourcing_Supplement_FixedPriceS_game
import Definitions.hex_a4.hex_0d.Def_ComplementarySourcing_Supplement_expectedSupplierProfit
import Definitions.hex_28.hex_58.Def_ComplementarySourcing_Supplement_expectedManufacturerProfit

open ComplementarySourcing
open ComplementarySourcing.Supplement

/-- **Theorem A3** (constant market risk, fixed wholesale price). Suppose `ϵ ≡ ϵ₀`,
`0 < ϵ₀ ≤ µr/2` and `ϵ₀/µ ≤ w ≤ r − ϵ₀/µ`. Then the first-mover disadvantage is reversed for both
the manufacturer and the supplier: `π^M_m > π^S_m` and `π^S_s > π^M_s`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), §A4, p.A20 (PDF 48), and Theorem A3, p.A22 (PDF 50).

**Formalization Note.** The constant law is the one-point law `ϵ = ![ϵ₀]`, `p = ![1]`. The
conclusion holds for every equilibrium `(sM, xM)` of Model (M) and `(sS, xS)` of Model (S). -/
theorem solution {μ α r w ε₀ xM xS : ℝ} {sM sS : ℝ → Fin 1 → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hε₀ : 0 < ε₀) (hε₀r : ε₀ ≤ μ * r / 2)
    (hw : ε₀ / μ ≤ w) (hw' : w ≤ r - ε₀ / μ)
    (hM : (Supplement.FixedPriceM.game μ α r w ![ε₀] ![1]).IsEquilibrium sM xM)
    (hS : (Supplement.FixedPriceS.game μ α r w ![ε₀] ![1]).IsEquilibrium sS xS) :
    (Supplement.FixedPriceM.game μ α r w ![ε₀] ![1]).leaderPayoff xM (sM xM) >
        Supplement.expectedManufacturerProfit μ α r xS w ![ε₀] ![1] (sS xS) ∧
      (Supplement.FixedPriceS.game μ α r w ![ε₀] ![1]).leaderPayoff xS (sS xS) >
        Supplement.expectedSupplierProfit μ α xM w ![ε₀] ![1] (sM xM) := by
          have hwμ : ε₀ ≤ w * μ := by rwa [div_le_iff₀ hμ] at hw
          have hrwμ : ε₀ ≤ (r - w) * μ := by
            have : ε₀ / μ ≤ r - w := by linarith
            rwa [div_le_iff₀ hμ] at this
          obtain ⟨hMf, hxM, hMopt⟩ := hM
          obtain ⟨hSf, hxS, hSopt⟩ := hS
          obtain ⟨hy0, hyopt⟩ := hMf 0 (Set.mem_Ici.mpr le_rfl) 0 trivial
          obtain ⟨hz0, hzopt⟩ := hSf 0 (Set.mem_Ici.mpr le_rfl) 0 trivial
          have hy1 := hyopt ε₀ (Set.mem_Ici.mpr hε₀.le)
          have hz1 := hzopt ε₀ (Set.mem_Ici.mpr hε₀.le)
          have hM0 := hMopt 0 (Set.mem_Ici.mpr le_rfl)
          have hS0 := hSopt 0 (Set.mem_Ici.mpr le_rfl)
          simp only [FixedPriceM.game, FixedPriceS.game, supplierStageProfit, manufacturerStageProfit,
            demand, expectedManufacturerProfit, expectedSupplierProfit, Fin.sum_univ_one,
            Matrix.cons_val_zero, Set.mem_Ici] at *
          simp only [mul_zero, zero_mul, add_zero, zero_add, min_self] at hy1 hz1 hM0 hS0
          have hy : ε₀ ≤ sM 0 0 := by
            by_contra h
            push_neg at h
            rw [min_eq_left h.le] at hy1
            nlinarith
          have hz : ε₀ ≤ sS 0 0 := by
            by_contra h
            push_neg at h
            rw [min_eq_left h.le] at hz1
            nlinarith
          rw [min_eq_right hy] at hM0
          rw [min_eq_right hz] at hS0
          have hw0 : 0 < w := by nlinarith
          have hrw0 : 0 < r - w := by nlinarith
          have hxM0 : xM = 0 := by
            have hmin := min_le_right (xM + sM xM 0 + α * xM * sM xM 0) ε₀
            have : (r - w) * (μ * min (xM + sM xM 0 + α * xM * sM xM 0) ε₀) ≤ (r - w) * (μ * ε₀) := by
              gcongr
            nlinarith
          have hxS0 : xS = 0 := by
            have hmin := min_le_right (sS xS 0 + xS + α * sS xS 0 * xS) ε₀
            have : w * (μ * min (sS xS 0 + xS + α * sS xS 0 * xS) ε₀) ≤ w * (μ * ε₀) := by
              gcongr
            nlinarith
          subst hxM0 hxS0
          simp only [mul_zero, zero_mul, add_zero, zero_add] at *
          rw [min_eq_right hy, min_eq_right hz] at *
          constructor <;> nlinarith
