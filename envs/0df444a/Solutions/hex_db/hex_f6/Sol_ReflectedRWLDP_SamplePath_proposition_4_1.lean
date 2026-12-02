-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:17.403273+00:00
-- url     : https://prove2.me/submissions/e126d14d-f583-40be-b640-b59996bd2c9c

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction
import Theorems.hex_00.hex_ad.Thm_ReflectedRWLDP_SamplePath_Bstar_finite
import Theorems.hex_16.hex_12.Thm_ReflectedRWLDP_SamplePath_proposition_4_1_i
import Theorems.hex_4c.hex_ec.Thm_ReflectedRWLDP_SamplePath_Bstar_shift_bound
import Theorems.hex_50.hex_ae.Thm_ReflectedRWLDP_SamplePath_Bstar_pos

open MeasureTheory Filter Topology Set
open scoped ENNReal

open MeasureTheory Filter ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    AntitoneOn (Bstar P U p) (Icc 0 (ybar P U p)) ∧
    ((∀ y ∈ Icc 0 (ybar P U p), Bstar P U p y ≠ ⊤) ∧
      ∃ L : NNReal, LipschitzOnWith L (fun y => (Bstar P U p y).toReal) (Icc 0 (ybar P U p))) ∧
    ∀ y ∈ Ico 0 (ybar P U p), 0 < Bstar P U p y ∧ Bstar P U p y < ⊤ := by
  have hfin : ∀ y : ℝ, 0 ≤ y → Bstar P U p y ≠ ⊤ := fun y hy => (Bstar_finite P U p h y hy).ne
  have hanti := proposition_4_1_i P U p h
  obtain ⟨L, hL⟩ := Bstar_shift_bound P U p h
  -- real-valued comparison on `[0, ȳ]`
  have key : ∀ x ∈ Icc 0 (ybar P U p), ∀ y ∈ Icc 0 (ybar P U p), x ≤ y →
      |(Bstar P U p x).toReal - (Bstar P U p y).toReal| ≤ L * (y - x) := by
    intro x hx y hy hxy
    have h1 : (Bstar P U p y).toReal ≤ (Bstar P U p x).toReal :=
      ENNReal.toReal_mono (hfin x hx.1) (hanti hx hy hxy)
    have h2 : (Bstar P U p x).toReal ≤ (Bstar P U p y).toReal + L * (y - x) := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin y hy.1, ENNReal.ofReal_ne_top⟩)
        (hL x y hx.1 hxy)
      rw [ENNReal.toReal_add (hfin y hy.1) ENNReal.ofReal_ne_top] at this
      rwa [ENNReal.toReal_ofReal (mul_nonneg L.2 (sub_nonneg.mpr hxy) : (0:ℝ) ≤ L * (y - x))] at this
    rw [abs_le]; constructor <;> nlinarith [L.2]
  refine ⟨hanti, ⟨fun y hy => hfin y hy.1, L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩,
    fun y hy => ⟨Bstar_pos P U p h y hy, (Bstar_finite P U p h y hy.1)⟩⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub]
    exact key x hx y hy hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact key y hy x hx hxy
