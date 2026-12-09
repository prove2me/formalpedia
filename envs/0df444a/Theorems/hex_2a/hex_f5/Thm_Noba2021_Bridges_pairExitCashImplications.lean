-- Prove2me | Theorems.hex_2a.hex_f5.Thm_Noba2021_Bridges_pairExitCashImplications
-- name    : Noba2021.Bridges.pairExitCashImplications
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:07:26.335384+00:00
-- url     : https://prove2.me/theorems/2af53993-0024-55c3-8653-c9fcb0fdaafa
-- title:
--   Two-sided passage determines paired cash timing
-- statement:
--   Distinguish the three exit cases without imposing pathwise no-jump assumptions.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_42.hex_c5.Thm_Noba2021_Bridges_pairFirstExitCash
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.pairExitCashImplications (Y Z : ℝ → ℝ) (a e : ℝ) (ha : 0 < a)
    (hy0 : Y 0 ∈ Icc 0 a) (hz0 : Z 0 ∈ Icc 0 a)
    (hyNeg : ∀ t < 0, Y t ∈ Icc 0 a) (hzNeg : ∀ t < 0, Z t ∈ Icc 0 a)
    (hY : PathHyp Y a) (hZ : PathHyp Z a)
    (hYr : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => Y (s:ℝ)) (Ici t) t)
    (hZr : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => Z (s:ℝ)) (Ici t) t)
    (hshift : ∀ t ≥ 0, Z t = Y t+e)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hL₁ : ∀ t < 0, L₁ t = 0) (hR₁ : ∀ t < 0, R₁ t = 0)
    (hL₂ : ∀ t < 0, L₂ t = 0) (hR₂ : ∀ t < 0, R₂ t = 0)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-L₂ t+R₂ t ∈ Icc 0 a)
    (hU₁ : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hU₂ : L₂.measure {t | Z t-L₂ t+R₂ t < a} = 0)
    (hD₁ : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hD₂ : R₂.measure {t | 0 < Z t-L₂ t+R₂ t} = 0)
    (ho : ∀ t ≥ 0, Y t-L₁ t+R₁ t ≤ Z t-L₂ t+R₂ t)
    (hl : ∀ t ≥ 0, L₁ t ≤ L₂ t) (hr : ∀ t ≥ 0, R₂ t ≤ R₁ t) :
    let U₁ := firstAbove (fun t (_ : Unit) => Y (t:ℝ)) a ()
    let D₁ := firstBelow (fun t (_ : Unit) => Y (t:ℝ)) 0 ()
    let U₂ := firstAbove (fun t (_ : Unit) => Z (t:ℝ)) a ()
    let D₂ := firstBelow (fun t (_ : Unit) => Z (t:ℝ)) 0 ()
    ((∀ s : ℝ≥0, U₁ = (s:WithTop ℝ≥0) → U₁ < D₁ → L₂ s-L₁ s = e) ∧
     (∀ s : ℝ≥0, U₂ = (s:WithTop ℝ≥0) → U₂ < D₂ → ∀ t : ℝ≥0, t < s → L₂ t-L₁ t = 0) ∧
     (¬ U₂ < D₂ → ∀ t : ℝ≥0, L₂ t-L₁ t = 0)) ∧
    ((∀ s : ℝ≥0, D₂ = (s:WithTop ℝ≥0) → D₂ < U₂ → R₁ s-R₂ s = e) ∧
     (∀ s : ℝ≥0, D₁ = (s:WithTop ℝ≥0) → D₁ < U₁ → ∀ t : ℝ≥0, t < s → R₁ t-R₂ t = 0) ∧
     (¬ D₁ < U₁ → ∀ t : ℝ≥0, R₁ t-R₂ t = 0)) := by sorry
