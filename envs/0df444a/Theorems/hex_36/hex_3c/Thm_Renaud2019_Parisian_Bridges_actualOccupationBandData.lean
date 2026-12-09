-- Prove2me | Theorems.hex_36.hex_3c.Thm_Renaud2019_Parisian_Bridges_actualOccupationBandData
-- name    : Renaud2019.Parisian.Bridges.actualOccupationBandData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:49:51.26206+00:00
-- url     : https://prove2.me/theorems/363c993d-0d85-52cd-9b28-c1cbf1ba2387
-- title:
--   The actual controlled reserve and occupation discount satisfy the band conditions
-- statement:
--   Combine the adapted band mask, path limits, funded initial atom and occupation-discount derivative.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_b0.hex_74.Thm_Renaud2019_Parisian_Bridges_adaptedOccupationDiscount
import Theorems.hex_fb.hex_56.Thm_Renaud2019_Parisian_Bridges_occupationDiscountGlobalExtension
import Theorems.hex_5d.hex_3b.Thm_Renaud2019_Parisian_Bridges_actualControlledReserveOneSidedLimits
import Theorems.hex_6d.hex_8d.Thm_Renaud2019_Parisian_Bridges_nestedAdaptedBandMask
import Theorems.hex_eb.hex_67.Thm_Renaud2019_Parisian_Bridges_initialBandFromRightReserveLimit
import Theorems.hex_f1.hex_b7.Thm_Renaud2019_Parisian_Bridges_initialDividendFundedByReserve
import Theorems.hex_3c.hex_9b.Thm_Renaud2019_Parisian_Bridges_bandBoundFromLeftMask
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.actualOccupationBandData {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x p q R : ℝ) (hD : IsParisianPolicy L x D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hR : |x| < R) :
    let U := riskProcess L x D
    let V (s : ℝ) := U s.toNNReal
    let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
    let S (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R) R ∧
        ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
    let Ui (ω : Ω) := x-rightLimit D 0 ω
    (Antitone S ∧ (∀ s, MeasurableSet[𝓕 s.toNNReal] (S s)) ∧
      MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) ∧
    (Measurable (Function.uncurry B) ∧ (∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) ∧
      (∀ s, Measurable[𝓕 s.toNNReal] (B s)) ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ ω, LipschitzOnWith ((p+q).toNNReal) (fun s => B s ω) (Ici 0)) ∧
      (∀ ω, ∀ᵐ s ∂volume, 0 < s →
        HasDerivAt (fun t => B t ω) (-(q+(if V s ω < 0 then p else 0))*B s ω) s)) ∧
    (∀ ω, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧
       Tendsto (fun s => V s ω) (𝓝[>] (0:ℝ)) (𝓝 (Ui ω)) ∧
       Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    (∀ ω t, 0 < t → (∀ s<t, ω ∈ S s) → V t ω ≤ R) := by sorry
