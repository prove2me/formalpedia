-- Prove2me | solution 1 for AESIndependence.Main.short_not
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:27:07.871944+00:00
-- url     : https://prove2.me/submissions/3ce97205-6c4c-4d17-b943-550cf55023ee

import Mathlib
import Definitions.hex_25.hex_c4.Def_AESIndependence_Main_Gadgets

open scoped BigOperators Classical
open AESIndependence.Main

namespace P2M_e3512765

theorem stateGate_not_eq {b d : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (D : Cipher b d F) (p : BitIndex b d) :
    stateGate D (.not p) = (translation (bitMask D p) : State d F → State d F) := by
  funext x q
  simp only [stateGate, gateAction, stateCoordinates, translation, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  rw [LinearEquiv.symm_apply_eq]
  funext r
  rw [Pi.add_apply, map_add, Pi.add_apply]
  unfold Function.update
  by_cases hq : q = p.1
  · subst hq
    by_cases hr : r = p.2
    · subst hr
      simp [bitMask]
    · have hne : (p.1, r) ≠ p := by
        intro h
        exact hr (by rw [← h])
      have hr' : p.2 ≠ r := fun h => hr h.symm
      simp [bitMask, hne, hr']
  · have hne : (q, r) ≠ p := by
      intro h
      exact hq (by rw [← h])
    simp [bitMask, hne, hq]

theorem translation_eq_gadget_zero {b d : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (D : Cipher b d F) (v : State d F) :
    translation v = gadget D 0 v := by
  simp [gadget]

end P2M_e3512765

theorem solution {b d : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (D : Cipher b d F) (p : BitIndex b d) :
    stateGate D (.not p) = (translation (bitMask D p) : State d F → State d F) ∧
    translation (bitMask D p) = gadget D 0 (bitMask D p) ∧
    ∃ w : GadgetWord d F, w.length = 1 ∧ (∀ a ∈ w, a.1 = 0) ∧
      gadgetWordAction D w = stateGate D (.not p) := by
  refine ⟨P2M_e3512765.stateGate_not_eq D p,
    P2M_e3512765.translation_eq_gadget_zero D (bitMask D p),
    [(0, bitMask D p)], rfl, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    rw [ha]
  · rw [P2M_e3512765.stateGate_not_eq D p, P2M_e3512765.translation_eq_gadget_zero D (bitMask D p)]
    funext x
    simp [gadgetWordAction, runWord]

