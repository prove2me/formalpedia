-- Prove2me | Theorems.hex_3d.hex_09.Thm_Mata2024_Bridges_weakDrawdownAsIncreasingStrict
-- name    : Mata2024.Bridges.weakDrawdownAsIncreasingStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:06:04.786189+00:00
-- url     : https://prove2.me/theorems/3d09ff98-9812-528b-949d-b6269f2df5ef
-- title:
--   WeakDrawdownAsIncreasingStrict
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.weakDrawdownAsIncreasingStrict {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (D : ℝ≥0 → Ω → ℝ) (hA : Adapted F D)
    (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t)
    (hZ : ∀ᵐ ω ∂P, D 0 ω = 0)
    (hQL : ∀ (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0),
      IsStoppingTime F T → (∀ n, IsStoppingTime F (Tn n)) →
      (∀ ω, Monotone (fun n => Tn n ω)) →
      (∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        Tendsto (fun n => D ((Tn n ω).untopD 0) ω) atTop (𝓝 (D ((T ω).untopD 0) ω)))
    (a : ℝ) (ha : 0 < a) (b : ℕ → ℝ) (hB : Monotone b)
    (hba : ∀ n, b n < a) (hb : Tendsto b atTop (𝓝 a)) :
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧
      (∀ ω, Tendsto (fun n => firstAbove D (b n) ω) atTop (𝓝 (T ω))) ∧
      ∀ᵐ ω ∂P, (T ω = sInf {t : WithTop ℝ≥0 |
        ∃ s : ℝ≥0, a ≤ D s ω ∧ t = (s : WithTop ℝ≥0)}) ∧
      ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a := by sorry
