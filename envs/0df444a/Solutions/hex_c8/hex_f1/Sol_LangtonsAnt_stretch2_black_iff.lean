-- Prove2me | solution 1 for LangtonsAnt.stretch2_black_iff
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:57.298943+00:00
-- url     : https://prove2.me/submissions/5cce8e22-2632-4b95-886b-b91cbeb7b62d

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_9a.hex_ad.Thm_LangtonsAnt_stretchN_black_iff

open LangtonsAnt in
theorem solution (L₁ L₂ : Leveling) (a b : Int) (n₁ n₂ : Nat) (σ : State)
    (hw₂ : ∀ z, b - 4 ≤ L₂.lev z → L₂.lev z < b → σ.col z = false)
    (hw₁ : ∀ y, a - 4 ≤ L₁.lev y → L₁.lev y < a → (stretchN L₂ b n₂ σ).col y = false) (y : Cell) :
    (stretchN L₁ a n₁ (stretchN L₂ b n₂ σ)).col y = true ↔
      ∃ z, σ.col z = true ∧ moveCell L₁ a n₁ (moveCell L₂ b n₂ z) = y := by
  rw [stretchN_black_iff L₁ a n₁ _ hw₁ y]
  constructor
  · rintro ⟨z', hz', e⟩
    obtain ⟨z, hz, e'⟩ := (stretchN_black_iff L₂ b n₂ σ hw₂ z').mp hz'
    exact ⟨z, hz, by rw [e', e]⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨moveCell L₂ b n₂ z, (stretchN_black_iff L₂ b n₂ σ hw₂ _).mpr ⟨z, hz, rfl⟩, e⟩
