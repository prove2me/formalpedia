-- Prove2me | solution 1 for KidneyCore.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:31:08.774387+00:00
-- url     : https://prove2.me/submissions/1d311e92-68c3-4827-98ff-75e49056abda

import Theorems.hex_94.hex_24.Thm_KidneyCore_theorem_7_rounding

open KidneyCore

theorem solution :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p 3 →
          M.μ {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : Exchange (M.economyAt ω).graph,
              (aggregateDeficit (M.economyAt ω)
                (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  logarithmicBound C₀ (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) :=
  fun g p hg hp0 hp1 => theorem_7_rounding g p 3 hg hp0 hp1 (by norm_num)
