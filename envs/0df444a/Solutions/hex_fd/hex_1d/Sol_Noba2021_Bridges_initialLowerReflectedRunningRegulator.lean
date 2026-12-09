-- Prove2me | solution 1 for Noba2021.Bridges.initialLowerReflectedRunningRegulator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:48:12.089628+00:00
-- url     : https://prove2.me/submissions/819258cb-274e-419c-9729-f8473b897cae

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0) (x : ℝ) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    ∀ t : ℝ, updR Y (fun _ => 0) t =
      if t<0 then 0 else max 0 (LevyExtrema.SBA.runSup (fun u => -p u) t.toNNReal-x) := by
  dsimp only
  let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
  let z (t : ℝ) := -p t.toNNReal
  intro t
  change updR Y (fun _ => 0) t = _
  by_cases ht : t < 0
  · rw [if_pos ht]
    unfold updR rsup
    have H (s : Iic t) : max 0 ((fun _ : ℝ => (0:ℝ)) s - Y s)=0 := by
      rw [show Y s=0 from if_pos (s.property.trans_lt ht)]
      simp
    simp_rw [H]
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    exact ciSup_const
  · rw [if_neg ht]
    let B (r : ℝ) := max 0 (z r-x)
    let A (r : ℝ) := max 0 (0-Y r)
    have hEq (r : ℝ) (hr : ¬r<0) : A r=B r := by
      change max (0:ℝ) (0-Y r) = max (0:ℝ) (z r-x)
      rw [show Y r=x+p r.toNNReal from if_neg hr]
      unfold z
      congr 1 <;> ring
    have hBD : ∀ r : ℝ, A r ≤ B r := by
      intro r
      by_cases h : r<0
      · change max 0 (0-Y r) ≤ B r
        rw [show Y r=0 from if_pos h,sub_zero,max_self]
        exact le_max_left _ _
      · exact (hEq r h).le
    have hBA (r : ℝ) (hr : r ≤ t) : ∃ q ≤ t, B r=A q := by
      by_cases h : r<0
      · refine ⟨0,le_of_not_gt ht,?_⟩
        rw [hEq 0 (lt_irrefl _)]
        have he : z r=z 0 := by unfold z; rw [Real.toNNReal_of_nonpos h.le,Real.toNNReal_zero]
        unfold B
        rw [he]
      · exact ⟨r,hr,(hEq r h).symm⟩
    have hpc : IsCadlag (fun u => -p u) := by
      intro u
      obtain ⟨l,hl⟩ := (hp u).2
      exact ⟨(hp u).1.neg,⟨-l,hl.neg⟩⟩
    obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound (fun u => -p u) hpc t.toNNReal
    have hz : BddAbove (z '' Iic t) := by
      refine ⟨C,fun _ ⟨r,hr,e⟩ => ?_⟩
      rw [← e]
      exact (le_abs_self _).trans (h r.toNNReal (Real.toNNReal_mono hr))
    have hB : BddAbove (range (fun r : Iic t => B r)) := by
      obtain ⟨C',hC'⟩ := hz
      exact ⟨max 0 (C'-x),fun _ ⟨r,e⟩ => e ▸ max_le_max le_rfl
        (sub_le_sub_right (hC' ⟨r,r.property,rfl⟩) _)⟩
    have hA : BddAbove (range (fun r : Iic t => A r)) := by
      obtain ⟨C',hC'⟩ := hB
      exact ⟨C',fun _ ⟨r,e⟩ => e ▸ (hBD r).trans (hC' ⟨r,rfl⟩)⟩
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    have hsup : rsup A t=rsup B t := by
      unfold rsup
      refine le_antisymm (ciSup_le (fun r => (hBD r).trans (le_ciSup hB r))) (ciSup_le fun r => ?_)
      obtain ⟨q,hq,he⟩ := hBA r r.property
      rw [he]
      exact le_ciSup hA ⟨q,hq⟩
    change rsup A t=_
    rw [hsup,Noba2021.Bridges.runningOverrunCompensation z t x hz]
    have hrun := (Noba2021.Bridges.shiftedRealRunningSup (fun u => -p u) 0 t).2
    simpa only [sub_zero] using congrArg (fun r : ℝ => max 0 (r-x)) hrun
