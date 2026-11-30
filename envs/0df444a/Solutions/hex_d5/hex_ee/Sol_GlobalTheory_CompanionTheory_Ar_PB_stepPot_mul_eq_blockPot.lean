-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.stepPot_mul_eq_blockPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:44.096651+00:00
-- url     : https://prove2.me/submissions/45f08586-7723-476a-acff-ed6767f12774

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_17.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_congr
import Theorems.hex_04.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_det_eq_sd_mul
import Theorems.hex_2a.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_pos
import Theorems.hex_7d.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_mul_re_of_pos
import Theorems.hex_c8.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_conj_re
import Theorems.hex_d9.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_blockDiag_conj
import Theorems.hex_64.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_posDef_conj
import Theorems.hex_2c.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_lead
import Theorems.hex_ec.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_stepCols_le
import Theorems.hex_c8.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_stepCols_gt
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_wIdx
import Theorems.hex_e8.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_omIdx
import Theorems.hex_1d.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_lt_zero
import Theorems.hex_a6.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_inFlagDomain_mul
import Theorems.hex_15.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_gramLog_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open StepBlock
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : ∀ (N j : ℕ) (i : Fin N) (Pi G h : Matrix (Fin N) (Fin N) ℂ), j ≤ N →
    IsPeriodGram j Pi G → IsBlockDiag j G → G.PosDef → IsBlockDiag j h → h.det ≠ 0 →
    InFlagDomain N j (Pi * h) ∧ stepPot N j i (Pi * h) = blockPot j i G h + Real.log ‖detFac j i h‖ := by
  intro N j i Pi G h hj hP hG hGp hh hd
  refine ⟨inFlagDomain_mul hP.1 hh hd, ?_⟩
  have hH := posDef_conj (h := h) hGp hd
  have hHb := blockDiag_conj hh hG
  have hg := gramLog_eq hP hh hH
  have zO : ∀ a b, ¬ Lt (N := N) (N - j) a → Lt (N := N) (N - j) b → h a b = 0 :=
    fun a b ha hb => hh a b fun e => ha (e.2 hb)
  have zW : ∀ a b, ¬ Ge (N := N) (N - j) a → Ge (N := N) (N - j) b → h a b = 0 :=
    fun a b ha hb => hh a b fun e => absurd hb (not_le.2 (e.1 (not_le.1 ha)))
  have hsplit : h.det = sd h (Lt (N - j)) * sd h (Ge (N - j)) := by
    rw [det_eq_sd_mul h (Lt (N - j)) (fun a ha b hb => zO a b ha hb)]
    congr 1
    exact sd_congr h fun a => by simp only [Lt, Ge]; omega
  have ndO : 0 < ‖sd h (Lt (N - j))‖ := norm_pos_iff.2 fun e => hd (by rw [hsplit, e, zero_mul])
  have ndW : 0 < ‖sd h (Ge (N - j))‖ := norm_pos_iff.2 fun e => hd (by rw [hsplit, e, mul_zero])
  have halfLog : ∀ d a : ℝ, 0 < d → 0 < a → (1 / 2) * Real.log (d ^ 2 * a) = (1 / 2) * Real.log a + Real.log d := by
    intro d a hd ha
    rw [Real.log_mul (by positivity) ha.ne', Real.log_pow]
    push_cast
    ring
  have rePos : ∀ {x : ℂ}, 0 < x → 0 < x.re := fun hx => (Complex.pos_iff.mp hx).1
  have logMul : ∀ x y : ℂ, 0 < x → 0 < y →
      (1 / 2) * Real.log (x * y).re = (1 / 2) * Real.log x.re + (1 / 2) * Real.log y.re := by
    intro x y hx hy
    rw [mul_re_of_pos hx hy, Real.log_mul (rePos hx).ne' (rePos hy).ne']
    ring
  have logW : (1 / 2) * Real.log (sd (hᴴ * G * h) (Ge (N - j))).re =
      (1 / 2) * Real.log (sd G (Ge (N - j))).re + Real.log ‖sd h (Ge (N - j))‖ := by
    rw [sd_conj_re h G _ zW]
    exact halfLog _ _ ndW (rePos (sd_pos hGp _))
  have logO : (1 / 2) * Real.log (sd (hᴴ * G * h) (Lt (N - j))).re =
      (1 / 2) * Real.log (sd G (Lt (N - j))).re + Real.log ‖sd h (Lt (N - j))‖ := by
    rw [sd_conj_re h G _ zO]
    exact halfLog _ _ ndO (rePos (sd_pos hGp _))
  have hN : sd (hᴴ * G * h) (Lt N) = sd (hᴴ * G * h) (Lt (N - j)) * sd (hᴴ * G * h) (Ge (N - j)) := by
    have key := sd_lead hHb j
    rw [Nat.sub_add_cancel hj] at key
    rw [key]
    congr 1
    exact sd_congr _ fun a => by have := a.2; simp only [Seg, Ge]; omega
  by_cases c1 : (i : ℕ) + 1 ≤ j
  · have stepA : stepPot N j i (Pi * h) =
        (1 / 2) * Real.log (sd (hᴴ * G * h) (Seg (N - j) (N - j + ((i : ℕ) + 1)))).re := by
      rw [stepPot, if_pos c1, hg, hg, sd_lead hHb, logMul _ _ (sd_pos hH _) (sd_pos hH _)]
      ring
    by_cases c2 : (i : ℕ) + 1 = j
    · have hS : sd (hᴴ * G * h) (Seg (N - j) (N - j + ((i : ℕ) + 1))) = sd (hᴴ * G * h) (Ge (N - j)) :=
        sd_congr _ fun a => by have := a.2; simp only [Seg, Ge]; omega
      have np : ¬ IsProperStep N j i := fun q => q.1 c2
      rw [stepA, hS, logW, blockPot, if_neg np, add_zero]
      by_cases c3 : (i : ℕ) + 1 = N
      · have om : ∀ T : Matrix (Fin N) (Fin N) ℂ, sd T (Lt (N - j)) = 1 := fun T => by
          rw [← sd_lt_zero T]
          exact sd_congr T fun a => by simp only [Lt]; omega
        have hdf : ∀ T : Matrix (Fin N) (Fin N) ℂ, detFac j i T = sd T (Ge (N - j)) := fun T => by
          rw [detFac, if_pos c2.ge, if_pos c3, minor_wIdx, minor_omIdx, om, mul_one]
        rw [hdf, hdf]
      · have hdf : ∀ T : Matrix (Fin N) (Fin N) ℂ, detFac j i T = sd T (Ge (N - j)) := fun T => by
          rw [detFac, if_pos c2.ge, if_neg c3, minor_wIdx, mul_one]
        rw [hdf, hdf]
    · have pr : IsProperStep N j i := ⟨c2, by omega⟩
      have hdf : ∀ T : Matrix (Fin N) (Fin N) ℂ, detFac j i T = 1 := fun T => by
        rw [detFac, if_neg (by omega), if_neg (by omega), mul_one]
      rw [stepA, blockPot, if_pos pr, hdf, hdf, minor_stepCols_le i c1]
      simp
  · have stepB : stepPot N j i (Pi * h) = (1 / 2) * Real.log (sd (hᴴ * G * h) (Ge (N - j))).re +
        (1 / 2) * Real.log (sd (hᴴ * G * h) (Lt ((i : ℕ) + 1 - j))).re := by
      rw [stepPot, if_neg c1, hg, hg, hg, hN, logMul _ _ (sd_pos hH _) (sd_pos hH _)]
      ring
    by_cases c3 : (i : ℕ) + 1 = N
    · have np : ¬ IsProperStep N j i := fun q => q.2 c3
      have hL : sd (hᴴ * G * h) (Lt ((i : ℕ) + 1 - j)) = sd (hᴴ * G * h) (Lt (N - j)) :=
        sd_congr _ fun a => by simp only [Lt]; omega
      have hdf : ∀ T : Matrix (Fin N) (Fin N) ℂ, detFac j i T = sd T (Ge (N - j)) * sd T (Lt (N - j)) := fun T => by
        rw [detFac, if_pos (by omega), if_pos c3, minor_wIdx, minor_omIdx]
      rw [stepB, hL, logW, logO, blockPot, if_neg np, add_zero, hdf, hdf,
        logMul _ _ (sd_pos hGp _) (sd_pos hGp _), norm_mul, Real.log_mul ndW.ne' ndO.ne']
      ring
    · have pr : IsProperStep N j i := ⟨by omega, c3⟩
      have hdf : ∀ T : Matrix (Fin N) (Fin N) ℂ, detFac j i T = sd T (Ge (N - j)) := fun T => by
        rw [detFac, if_pos (by omega), if_neg c3, minor_wIdx, mul_one]
      rw [stepB, logW, blockPot, if_pos pr, hdf, hdf, minor_stepCols_gt i c1]
      ring
end GlobalTheory.CompanionTheory.Ar.PB
