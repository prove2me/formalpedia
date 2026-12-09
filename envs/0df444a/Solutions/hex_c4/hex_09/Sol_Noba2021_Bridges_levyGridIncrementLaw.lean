-- Prove2me | solution 1 for Noba2021.Bridges.levyGridIncrementLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:33:43.022916+00:00
-- url     : https://prove2.me/submissions/59416ae7-219f-4851-b391-6146415b16b9

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (n : ℕ) (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    P.map (fun ω (i : Fin n) => X (u i.succ) ω-X (u i.castSucc) ω) =
      Q.map (fun ω (i : Fin n) => Y (u i.succ) ω-Y (u i.castSucc) ω) := by
  let U (i : Fin n) := increment X (u i.castSucc) (u i.succ)
  let V (i : Fin n) := increment Y (u i.castSucc) (u i.succ)
  have hUx : ∀ i, Measurable (U i) := fun i => (hXm _).sub (hXm _)
  have hVy : ∀ i, Measurable (V i) := fun i => (hYm _).sub (hYm _)
  change P.map (fun ω i => U i ω) = Q.map (fun ω i => V i ω)
  rw [(hX.indep_increments n u hu).map_fun_eq_pi_map (fun i => (hUx i).aemeasurable),
      (hY.indep_increments n u hu).map_fun_eq_pi_map (fun i => (hVy i).aemeasurable)]
  congr 1
  funext i
  have ht : u i.castSucc ≤ u i.succ := hu (by
    change i.val ≤ i.val+1
    omega)
  let s := u i.castSucc
  let d := u i.succ-s
  have hsd : s+d = u i.succ := add_tsub_cancel_of_le ht
  have H := (hX.stationary_increments s d).map_eq
  have K := (hY.stationary_increments s d).map_eq
  rw [hsd] at H K
  have hX0 : increment X 0 d = X d := by
    funext ω; simp [increment,hX.start_zero]
  have hY0 : increment Y 0 d = Y d := by
    funext ω; simp [increment,hY.start_zero]
  rw [hX0] at H
  rw [hY0] at K
  exact H.trans ((hLaw d).trans K.symm)
