-- Prove2me | solution 1 for Noba2021.Bridges.runningOverrunCompensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:07:03.488801+00:00
-- url     : https://prove2.me/submissions/0b223b85-7297-4335-9ab6-b9ce1e1604db

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution (h : ℝ → ℝ) (t g : ℝ) (hb : BddAbove (h '' Iic t)) :
    rsup (fun s => max 0 (h s-g)) t = max 0 (rsup h t-g) := by
  let m := rsup h t
  let Q (s : Iic t) := max 0 (h s-g)
  letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
  have hb' : BddAbove (range (fun s : Iic t => h s)) := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨B,fun _ ⟨s,e⟩ => e ▸ hB ⟨s,s.2,rfl⟩⟩
  have hu (s : Iic t) : Q s ≤ max 0 (m-g) :=
    max_le_max le_rfl (sub_le_sub_right (le_ciSup hb' s) _)
  have hQ : BddAbove (range Q) := ⟨_,fun _ ⟨s,e⟩ => e ▸ hu s⟩
  change (⨆ s, Q s) = max 0 (m-g)
  refine le_antisymm (ciSup_le hu) (max_le ?_ ?_)
  · exact (le_max_left 0 (h t-g)).trans (le_ciSup hQ ⟨t,mem_Iic.mpr le_rfl⟩)
  · apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro s
    have H := (le_max_right 0 (h s-g)).trans (le_ciSup hQ s)
    linarith
