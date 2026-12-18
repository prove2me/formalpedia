-- Prove2me | solution 1 for MlDsaJose.pureMsg_injective
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:53:19.636488+00:00
-- url     : https://prove2.me/submissions/0c6bd785-bdca-44c9-b15e-023635c44142

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

open MlDsaJose

private theorem byteOf_inj (a b : ℕ) (ha : a < 256) (hb : b < 256) (h : byteOf a = byteOf b) : a = b := by
  have := congrArg Fin.val h
  simp only [byteOf, Fin.val_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem solution (c₁ c₂ M₁ M₂ x : List Byte)
    (h₁ : pureMsg c₁ M₁ = some x) (h₂ : pureMsg c₂ M₂ = some x) : c₁ = c₂ ∧ M₁ = M₂ := by
  unfold pureMsg at h₁ h₂
  split_ifs at h₁ h₂ with hc1 hc2
  simp only [Option.some.injEq] at h₁ h₂
  have hx := h₁.trans h₂.symm
  simp only [List.cons.injEq] at hx
  obtain ⟨-, hl, hrest⟩ := hx
  have hlen : c₁.length = c₂.length :=
    byteOf_inj _ _ (by omega) (by omega) hl
  exact List.append_inj hrest hlen
