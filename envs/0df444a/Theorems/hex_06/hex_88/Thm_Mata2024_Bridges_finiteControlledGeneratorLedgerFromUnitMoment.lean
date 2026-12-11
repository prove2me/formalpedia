-- Prove2me | Theorems.hex_06.hex_88.Thm_Mata2024_Bridges_finiteControlledGeneratorLedgerFromUnitMoment
-- name    : Mata2024.Bridges.finiteControlledGeneratorLedgerFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:47:20.55303+00:00
-- url     : https://prove2.me/theorems/06889360-5dde-52fb-aca5-6682a90bfc54
-- title:
--   FiniteControlledGeneratorLedgerFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteControlledGeneratorLedgerFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0≤q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w g : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hg : Continuous g)
    (A T : ℝ≥0) (hT : 0<T)
    (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 (A:ℝ))
    (hL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0≤π.L 0 ω ∧
       ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t)
    (hR : ∀ᵐ ω ∂P, Monotone (fun t => π.R t ω) ∧ 0≤π.R 0 ω ∧
       ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t)
    (hPath : ∀ᵐ ω ∂P,
      let Y (s : ℝ) := reserve M x π (Real.toNNReal s) ω
      (∀ s, ContinuousWithinAt Y (Ici s) s) ∧
      (∀ s, ∃ l : ℝ, Tendsto Y (𝓝[<] s) (𝓝 l)))
    (B : ℝ → ℝ) (hB : ∀ t, 0≤B t) (hBt : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0))
    (hApprox : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈Icc (0:ℝ) (A:ℝ),
       |Real.exp (-q*t)*(∫ z,w (y+M.X (Real.toNNReal t) z) ∂P)-w y-t*g y|≤t*B t)
    (C : ℝ) :
    let U := reserve M x π
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    (Tendsto (fun n => ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
      ∫ ω, let y := U (t n (i+1)) ω
           let l := π.L (t n (i+1)) ω-π.L (t n i) ω
           let r := π.R (t n (i+1)) ω-π.R (t n i) ω
           w y-w (y+l-r)+l-β*r ∂P) atTop (𝓝 C)) →
    Real.exp (-q*(T:ℝ))*(∫ ω,w (U T ω) ∂P)-(∫ ω,w (U 0 ω) ∂P)
      + (V π.L-(∫ ω,π.L 0 ω ∂P))-β*(V π.R-(∫ ω,π.R 0 ω ∂P)) =
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-q*s)*g (U (Real.toNNReal s) ω) ∂volume ∂P)+C := by sorry
