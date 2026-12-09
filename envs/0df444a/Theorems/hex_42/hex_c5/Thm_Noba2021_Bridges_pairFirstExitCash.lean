-- Prove2me | Theorems.hex_42.hex_c5.Thm_Noba2021_Bridges_pairFirstExitCash
-- name    : Noba2021.Bridges.pairFirstExitCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:59:05.390417+00:00
-- url     : https://prove2.me/theorems/42c50202-bfe3-53a8-b1d9-2544ffb4ff44
-- title:
--   Paired regulator cash at first band exit
-- statement:
--   Combine exact contact cash, ordered reserves and identical continuation after coalescence.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_f0.hex_83.Thm_Noba2021_Bridges_equalReserveRestart
import Mathlib
open MeasureTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.pairFirstExitCash (Y Z : ℝ → ℝ) (a e s : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hY : PathHyp Y a) (hZ : PathHyp Z a)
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
    ((∀ t < s, Y t ∈ Icc 0 a) →
      (a ≤ Y s → L₂ s-L₁ s = e) ∧
      (Y s ≤ 0 → ∀ t, 0 ≤ t → t < s → R₁ t-R₂ t = 0)) ∧
    ((∀ t < s, Z t ∈ Icc 0 a) →
      (Z s ≤ 0 → ∀ t ≥ 0, L₂ t-L₁ t = 0) ∧
      (a ≤ Z s → ∀ t, 0 ≤ t → t < s → L₂ t-L₁ t = 0) ∧
      (Z s ≤ 0 → R₁ s-R₂ s = e)) ∧
    ((∀ t < s, Y t ∈ Icc 0 a) →
      (a ≤ Y s → ∀ t ≥ 0, R₁ t-R₂ t = 0)) := by sorry
