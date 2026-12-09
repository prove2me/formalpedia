-- Prove2me | solution 1 for Noba2021.Bridges.rawFirstPositiveJumpClockStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:26.157527+00:00
-- url     : https://prove2.me/submissions/3f9b71f8-5db1-4348-8218-0691d4978371

import Theorems.hex_e0.hex_82.Thm_Noba2021_Bridges_rawFirstPositiveJumpClock
import Theorems.hex_d5.hex_15.Thm_Noba2021_Bridges_gridPositiveJumpEventMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0 → Ω → ℝ), Adapted F X → IsStoppingTime F (fun ω => (G (fun t => X t ω):WithTop ℝ≥0))) ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else p x.toNNReal
        G p=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0<s ∧ Function.leftLim Y s < Y s}) := by
  classical
  obtain ⟨G,hG,hEq,hActual⟩ := Noba2021.Bridges.rawFirstPositiveJumpClock
  refine ⟨G,hG,?_,hActual⟩
  intro Ω mΩ F hF X hX
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (f:=F) (τ:=fun ω => (G (fun t => X t ω):WithTop ℝ≥0)) ?_
  intro t
  let δ (T : ℝ≥0) (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let e (T : ℝ≥0) (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ T n)
  let O (T : ℝ≥0) (ω : Ω) := ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
      1/((m:ℝ)+1)<X (e T n (i+1)) ω-X (e T n i) ω
  let B (r : ℚ) := if (0:ℝ)<(r:ℝ) ∧ Real.toNNReal (r:ℝ)<t
    then {ω | O (Real.toNNReal (r:ℝ)) ω} else ∅
  have hB (r : ℚ) : MeasurableSet[F t] (B r) := by
    by_cases h : (0:ℝ)<(r:ℝ) ∧ Real.toNNReal (r:ℝ)<t
    · have hM : MeasurableSet[F (Real.toNNReal (r:ℝ))] {ω | O (Real.toNNReal (r:ℝ)) ω} :=
        Noba2021.Bridges.gridPositiveJumpEventMeasurable F X hX _
      have hM' : MeasurableSet[F t] {ω | O (Real.toNNReal (r:ℝ)) ω} :=
        F.mono h.2.le _ hM
      rw [show B r={ω | O (Real.toNNReal (r:ℝ)) ω} from if_pos h]
      exact hM'
    · rw [show B r=∅ from if_neg h]
      exact @MeasurableSet.empty Ω (F t)
  have hE : {ω | (G (fun s => X s ω):WithTop ℝ≥0) < (t:WithTop ℝ≥0)} = ⋃ r : ℚ, B r := by
    ext ω
    change G (fun s => X s ω)<(t:ℝ≥0∞) ↔ _
    rw [hEq,iInf_lt_iff,mem_iUnion]
    constructor
    · rintro ⟨r,hr⟩
      split_ifs at hr with h
      · have ht := WithTop.coe_lt_coe.mp hr
        refine ⟨r,?_⟩
        unfold B
        rw [if_pos (show (0:ℝ)<(r:ℝ) ∧ Real.toNNReal (r:ℝ)<t from ⟨h.1,ht⟩)]
        exact h.2
      · exact (not_lt_of_ge le_top hr).elim
    · rintro ⟨r,hr⟩
      unfold B at hr
      split_ifs at hr with h
      · have ho : O (Real.toNNReal (r:ℝ)) ω := hr
        refine ⟨r,?_⟩
        rw [if_pos (show (0:ℝ)<(r:ℝ) ∧ O (Real.toNNReal (r:ℝ)) ω from ⟨h.1,ho⟩)]
        exact WithTop.coe_lt_coe.mpr h.2
      · exact hr.elim
  change MeasurableSet[F t] {ω | G (fun s => X s ω) < (t:ℝ≥0∞)}
  exact hE.symm ▸ (MeasurableSet.iUnion hB)
