-- Prove2me | solution 1 for OnlineWass.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:42:24.282014+00:00
-- url     : https://prove2.me/submissions/eb7508e7-2794-424d-a2eb-dbcbcd6acf85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_ef.hex_88.Def_OnlineWass_wasserstein
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd
import Definitions.hex_4b.hex_36.Def_OnlineWass_benchmarks
import Theorems.hex_59.hex_34.Thm_OnlineWass_exists_fluid_plan
import Theorems.hex_8d.hex_dd.Thm_OnlineWass_exists_tieBreak
import Theorems.hex_98.hex_ef.Thm_OnlineWass_regret_wellDefined
import Theorems.hex_41.hex_28.Thm_OnlineWass_regret_decomposition
import Theorems.hex_30.hex_2b.Thm_OnlineWass_display_32
import Theorems.hex_8b.hex_d4.Thm_OnlineWass_display_33

open MeasureTheory
open scoped ENNReal

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (hT : 0 < T) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] :
    ((∃ p, IsDualMinimizer M c Phat p) ∧
      (∀ p, IsDualMinimizer M c Phat p → ∃ xhat, IsFluidPlan M c Phat p xhat) ∧
      ∃ sel, IsTieBreak M sel) ∧
    ∀ (phat : Fin m → ℝ) (xhat : Θ → Fin k → ℝ), IsFluidPlan M c Phat phat xhat →
    ∀ (sel : (Fin m → ℝ) → Θ → Fin k → ℝ), IsTieBreak M sel →
    ∀ (WT : ℝ), 0 ≤ WT →
    ∀ (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
      deviationBudget P Phat ≤ ENNReal.ofReal WT →
      Integrable (fun H => offlineValue M c H) (Measure.pi P) ∧
      Integrable (fun H => onlineReward M sel (gammaHat M Phat xhat) c H) (Measure.pi P) ∧
      ∫ H, (offlineValue M c H - onlineReward M sel (gammaHat M Phat xhat) c H) ∂Measure.pi P ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * √(T : ℝ) + q * (m : ℝ) +
          2 * (q + 1) * ((m : ℝ) + 1) * WT ∧
      ∫ H, (offlineValue M c H - onlineReward M sel (gammaHat M Phat xhat) c H) ∂Measure.pi P ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ) + 2 * (q + 1) * ((m : ℝ) + 1)) *
          max (√(T : ℝ)) WT := by
  obtain ⟨hmin, hplan_ex⟩ := exists_fluid_plan M q hA hρ hf0 hT c hc Phat
  refine ⟨⟨hmin, hplan_ex, exists_tieBreak M hA.toAssumption1ab hρ⟩, ?_⟩
  intro phat xhat hplan sel hsel WT hWT P _ hW
  obtain ⟨hint_off, hint_on, _, _⟩ :=
    regret_wellDefined M hA.toAssumption1ab hρ hT c hc (gammaHat M Phat xhat) sel hsel P
  let p' : Fin m → ℝ := fun i => min (phat i) q
  have hp'_nn : 0 ≤ p' := fun i => le_min (hplan.phat_nonneg i) hA.q_pos.le
  obtain ⟨hdec1, hdec2⟩ :=
    regret_decomposition M q hA hρ hf0 hT c hc (gammaHat M Phat xhat) sel hsel P p' hp'_nn
  have h32 := display_32 M q hA hρ hf0 hT c hc Phat phat xhat hplan sel hsel P WT hWT hW
  have h33 := display_33 M q hA hρ hf0 hT c hc Phat phat xhat hplan sel hsel P
  have hsub_eq :
      ∫ H, (offlineValue M c H - onlineReward M sel (gammaHat M Phat xhat) c H) ∂Measure.pi P =
        ∫ H, offlineValue M c H ∂Measure.pi P -
          ∫ H, onlineReward M sel (gammaHat M Phat xhat) c H ∂Measure.pi P :=
    integral_sub hint_off hint_on
  have hbound1 :
      ∫ H, (offlineValue M c H - onlineReward M sel (gammaHat M Phat xhat) c H) ∂Measure.pi P ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * √(T : ℝ) + q * (m : ℝ) +
          2 * (q + 1) * ((m : ℝ) + 1) * WT := by
    rw [hsub_eq]; dsimp [p'] at hdec1 hdec2; linarith
  have hbound2 :
      ∫ H, (offlineValue M c H - onlineReward M sel (gammaHat M Phat xhat) c H) ∂Measure.pi P ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ) + 2 * (q + 1) * ((m : ℝ) + 1)) *
          max (√(T : ℝ)) WT := by
    have hsqrt_ge1 : (1 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
    have hle1 : √(T : ℝ) ≤ max (√(T : ℝ)) WT := le_max_left _ _
    have hle2 : WT ≤ max (√(T : ℝ)) WT := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ max (√(T : ℝ)) WT := hsqrt_ge1.trans hle1
    have hq_nn : 0 ≤ q := hA.q_pos.le
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hc1 : 0 ≤ (m : ℝ) / 2 + (m : ℝ) * q * (q + 1) := by positivity
    have hc2 : 0 ≤ q * (m : ℝ) := by positivity
    have hc3 : 0 ≤ 2 * (q + 1) * ((m : ℝ) + 1) := by positivity
    nlinarith
  exact ⟨hint_off, hint_on, hbound1, hbound2⟩
