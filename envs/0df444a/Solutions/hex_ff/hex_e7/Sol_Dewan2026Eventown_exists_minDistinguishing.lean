-- Prove2me | solution 1 for Dewan2026Eventown.exists_minDistinguishing
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:02:50.266116+00:00
-- url     : https://prove2.me/submissions/ace569c3-1922-4841-a9c6-866a15de52f2

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown

open Finset

theorem solution {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ S, IsMinDistinguishing F S := by
  classical
  have hne : ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => Distinguishes F S)).Nonempty :=
    ⟨Finset.univ, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, fun A _ B _ h => by simpa using h⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, hS.2, fun S' hS' hd => ?_⟩
  have := hmin S' (by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.subset_univ _, hd⟩)
  have := Finset.card_lt_card hS'
  omega


