-- Prove2me | solution 1 for LangtonsAnt.finishL_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:29.035984+00:00
-- url     : https://prove2.me/submissions/c40f9908-bfa4-4915-94fa-777e36f44989

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_a1.hex_aa.Thm_LangtonsAnt_aboveChkS_sound
import Theorems.hex_7e.hex_05.Thm_LangtonsAnt_belowChkS_sound
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound

open LangtonsAnt in
theorem solution {w : Drift} {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {cs : List Spec}
    (h : finishL w b cs = true) :
    ∃ r : Strip, HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
      Sided (fun z => inStrip w r z = true) (layers ν cs) := by
  unfold finishL at h
  simp only [Bool.and_eq_true] at h
  refine ⟨stripOf w b.ps, certChk_sound hb h.1, ?_⟩
  unfold Sided
  refine all_layers ν (fun a ha => ?_) h.2
  rw [Bool.or_eq_true] at ha
  rcases ha with ha | ha
  · exact Or.inl (belowChkS_sound ha)
  · exact Or.inr (aboveChkS_sound ha)
