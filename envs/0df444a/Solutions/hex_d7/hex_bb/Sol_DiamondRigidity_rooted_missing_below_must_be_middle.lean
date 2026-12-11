-- Prove2me | solution 1 for DiamondRigidity.rooted_missing_below_must_be_middle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:42:00.821974+00:00
-- url     : https://prove2.me/submissions/d2c08bb0-94d3-45e8-a83e-cf521e73e34b

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_82.hex_07.Thm_DiamondRigidity_Poset_lt_irrefl
import Theorems.hex_54.hex_b8.Thm_DiamondRigidity_Poset_lt_trans
import Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem

open DiamondRigidity DiamondRigidity.Poset

theorem solution {α : Type} (P : Poset α) {U F : α → Prop}
    {bot d₀ x a b c d : α}
    (hU : ∀ y, F y → U y) (hbot_min : ∀ y, U y → P.le bot y)
    (hbotF : F bot) (hd0F : F d₀) (hxd0 : P.lt x d₀)
    (hdf : DiamondFree P F)
    (ha : F a ∨ a = x) (hb : F b ∨ b = x) (hc : F c ∨ c = x) (hd : F d ∨ d = x)
    (hdiam : IsDiamond P a b c d) :
    (b = x ∧ F c ∧ F d) ∨ (c = x ∧ F b ∧ F d) := by
  have hx_ne_a : a ≠ x := by
    intro hax; subst hax
    have hb_ne : b ≠ a := fun h => P.lt_irrefl (h ▸ hdiam.1)
    have hc_ne : c ≠ a := fun h => P.lt_irrefl (h ▸ hdiam.2.1)
    have hd_ne : d ≠ a := fun h => P.lt_irrefl (P.lt_trans hdiam.1 (h ▸ hdiam.2.2.1))
    exact not_incomp_below_of_bot_mem P hU hbot_min hbotF hdf
      (hb.resolve_right hb_ne) (hc.resolve_right hc_ne) (hd.resolve_right hd_ne)
      hdiam.2.2.1 hdiam.2.2.2.1 hdiam.2.2.2.2
  have hx_ne_d : d ≠ x := by
    intro hdx; subst hdx
    have hb_ne : b ≠ d := fun h => P.lt_irrefl (h ▸ hdiam.2.2.1)
    have hc_ne : c ≠ d := fun h => P.lt_irrefl (h ▸ hdiam.2.2.2.1)
    exact not_incomp_below_of_bot_mem P hU hbot_min hbotF hdf
      (hb.resolve_right hb_ne) (hc.resolve_right hc_ne) hd0F
      (P.lt_trans hdiam.2.2.1 hxd0) (P.lt_trans hdiam.2.2.2.1 hxd0) hdiam.2.2.2.2
  have haF := ha.resolve_right hx_ne_a
  have hdF := hd.resolve_right hx_ne_d
  rcases hb with hbF | hbx
  · rcases hc with hcF | hcx
    · exact False.elim (hdf a b c d haF hbF hcF hdF hdiam)
    · exact Or.inr ⟨hcx, hbF, hdF⟩
  · have hc_ne : c ≠ x := by
      intro hcx; rw [hbx, hcx] at hdiam
      exact hdiam.2.2.2.2.1 (P.le_refl x)
    exact Or.inl ⟨hbx, hc.resolve_right hc_ne, hdF⟩
