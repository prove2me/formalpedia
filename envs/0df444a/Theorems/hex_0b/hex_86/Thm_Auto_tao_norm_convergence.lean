-- Prove2me | Theorems.hex_0b.hex_86.Thm_Auto_tao_norm_convergence
-- name    : Auto.tao_norm_convergence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:13.899145+00:00
-- url     : https://prove2.me/theorems/0b862e98-3a9e-4380-b635-66c466107051
-- title:
--   Auto: tao norm convergence
-- statement:
--   **Tao's norm-convergence theorem**
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Tao.lean#L212-L314
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Tao.lean#L212-L314

module
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Auto
open Filter MeasureTheory
open scoped Topology ENNReal BigOperators
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Auto.tao_norm_convergence
    {n : ℕ} [IsProbabilityMeasure μ]
    {T : Fin n → X → X}
    (hT : ∀ i, MeasurePreserving (T i) μ μ := by assumption)
    (hT' : ∀ i j x, T i (T j x) = T j (T i x) := by assumption)
    (hT'' : ∀ i, Function.Bijective (T i) := by assumption)
    {f : Fin n → X → ℂ} (hf : ∀ i, MemLp (f i) ∞ μ := by assumption) :
    ∃ g : X → ℂ, MemLp g 2 μ ∧
      Tendsto (fun N => eLpNorm (nCT.multipleErgodicAverage f T N - g) 2 μ)
        atTop (𝓝 0) := by sorry
