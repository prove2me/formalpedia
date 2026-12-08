-- Prove2me | solution 1 for MFIrrev.Equilibrium.hitTime_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:38:28.508585+00:00
-- url     : https://prove2.me/submissions/7ad4b639-80ff-4aa9-b4e8-d75383416dfd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1d.hex_25.Thm_MFIrrev_Equilibrium_hitTime_isStoppingTime
import Theorems.hex_c9.hex_8e.Thm_MFIrrev_Equilibrium_hitTime_value

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open MFIrrev.Equilibrium

theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      IsStoppingTime S.ℱ (hitTime m S a x) ∧
      ∫ ω, stopPayoff m S Q x (hitTime m S a x) ω ∂(Pcond P S i) = vStop m P S Q x i := by
  intro x hx i
  exact ⟨hitTime_isStoppingTime m P S hS a x,
    hitTime_value m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha hreg x hx i⟩
