-- Prove2me | solution 1 for Mata2024.Bridges.upperReflectionAtJumpRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:17.548333+00:00
-- url     : https://prove2.me/submissions/1127f815-3d9b-490e-af7b-e57d58aa1886

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fd.hex_53.Thm_Mata2024_Bridges_runningSupConcatenation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (Y X : ℝ≥0→ℝ) (hY : IsCadlag Y) (hX : IsCadlag X)
    (s : ℝ≥0) (hs : 0<s) (hCont : ContinuousWithinAt Y (Iio s) s)
    (hBefore : ∀ t<s,X t=Y t) (b x z : ℝ) (hAt : X s=Y s+z) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let w := min b (U x Y s+z)
    (∀ t<s,U x X t=U x Y t) ∧ U x X s=w ∧
      ∀ t,U x X (s+t)=U w (fun u => X (s+u)-X s) t := by
  dsimp only
  let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) := b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
  let w := min b (U x Y s+z)
  have bd (p : ℝ≥0→ℝ) (hp : IsCadlag p) (t : ℝ≥0) : BddAbove (p '' Icc 0 t) := by
    obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound p hp t
    exact ⟨C,fun _ ⟨q,hq,e⟩ => e ▸ (le_abs_self _).trans (h q hq.2)⟩
  have hBefore' (t : ℝ≥0) (ht : t<s) : U x X t=U x Y t := by
    have H : X '' Icc 0 t=Y '' Icc 0 t := image_congr (fun q hq => hBefore q (hq.2.trans_lt ht))
    simp only [U,LevyExtrema.SBA.runSup,H,hBefore t ht]
  let S := LevyExtrema.SBA.runSup Y s
  let T := LevyExtrema.SBA.runSup X s
  have hSup : T=max S (X s) := by
    apply le_antisymm
    · apply csSup_le ((nonempty_Icc.mpr bot_le).image X)
      rintro y ⟨t,ht,rfl⟩
      rcases ht.2.eq_or_lt with he|hl
      · rw [he]; exact le_max_right ..
      · rw [hBefore t hl]
        exact (le_csSup (bd Y hY s) ⟨t,ht,rfl⟩).trans (le_max_left ..)
    · apply max_le
      · have hbY : Y s≤T := by
          haveI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
          apply le_of_tendsto hCont
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [← hBefore t ht]
          exact le_csSup (bd X hX s) ⟨t,⟨bot_le,ht.le⟩,rfl⟩
        apply csSup_le ((nonempty_Icc.mpr bot_le).image Y)
        rintro y ⟨t,ht,rfl⟩
        rcases ht.2.eq_or_lt with he|hl
        · rwa [he]
        · rw [← hBefore t hl]
          exact le_csSup (bd X hX s) ⟨t,ht,rfl⟩
      · exact le_csSup (bd X hX s) ⟨s,⟨bot_le,le_rfl⟩,rfl⟩
  have hW : U x X s=w := by
    change b-(max (b-x) T-X s)=min b (b-(max (b-x) S-Y s)+z)
    rw [hSup,← max_assoc,hAt]
    by_cases h : max (b-x) S≤Y s+z
    · rw [max_eq_right h,min_eq_left (by linarith)]
      ring
    · have h' := (le_of_not_ge h)
      rw [max_eq_left h',min_eq_right (by linarith)]
      ring
  change (∀ t<s,U x X t=U x Y t) ∧ U x X s=w ∧ _
  refine ⟨hBefore',hW,?_⟩
  intro t
  let V (u : ℝ≥0) := X (s+u)-X s
  have H := Mata2024.Bridges.runningSupConcatenation X s t (bd X hX _)
  have E : b-w=max (b-x) T-X s := by rw [←hW]; dsimp [U,T]; ring
  change U x X (s+t)=U w V t
  dsimp only [U]
  rw [H,E,← max_assoc]
  change b-(max (max (b-x) T) (X s+LevyExtrema.SBA.runSup V t)-X (s+t)) =
    b-(max (max (b-x) T-X s) (LevyExtrema.SBA.runSup V t)-(X (s+t)-X s))
  let Q := LevyExtrema.SBA.runSup V t
  let A := max (b-x) T
  have E' : max A (X s+Q)=X s+max (A-X s) Q := by
    rcases le_total A (X s+Q) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
    · rw [max_eq_left h,max_eq_left (by linarith)]
      ring
  change b-(max A (X s+Q)-X (s+t))=b-(max (A-X s) Q-(X (s+t)-X s))
  rw [E']; ring
