-- Prove2me | solution 1 for Freiman.lower_one_step
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T12:57:40.633026+00:00
-- url     : https://prove2.me/submissions/4b937f41-0737-47f9-b184-f4ac298771be

import Theorems.hex_4c.hex_ea.Thm_Freiman_lower_geometry_cover
import Theorems.hex_68.hex_23.Thm_Freiman_lower_suffix_targets
import Theorems.hex_c8.hex_f8.Thm_Freiman_lower_p97_target
import Theorems.hex_10.hex_d0.Thm_Freiman_lower_late_entry_domain
import Theorems.hex_ae.hex_47.Thm_Freiman_lower_priority_choice
import Theorems.hex_5e.hex_85.Thm_Freiman_lower_selected_words
import Theorems.hex_6e.hex_50.Thm_Freiman_lower_parameter_extension
import Theorems.hex_26.hex_5b.Thm_Freiman_lower_parameter_normalize
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem solution (t : ℝ) (h : ℕ → LowerPair) (n : ℕ) (hh : lowerHistory t h n) :
    lowerHasValue t ∨ ∃ l : LowerLabel, lowerOffered (h n) l ∧ lowerPriority t (h n) l ∧
      lowerState t (lowerChild (h n) l) := by
  have hs := hh.2.1 n (le_refl n)
  rcases lower_geometry_cover t (h n) hs (lower_suffix_targets t h n hh)
    (lower_p97_target t h n hh) (lower_late_entry_domain t h n hh) with he | hc
  · exact Or.inl he
  · rcases lower_priority_choice t h n hh hc with ⟨l,hl,hp,hg,ht⟩
    rcases lower_selected_words t h n hh l hl with ⟨ha,he,_⟩
    exact Or.inr ⟨l,hl,hp,ha,hg,ht,lower_parameter_extension _ _ (lower_parameter_normalize _ hs.2.2.2) he⟩
