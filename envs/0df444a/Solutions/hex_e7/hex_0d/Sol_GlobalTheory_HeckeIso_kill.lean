-- Prove2me | solution 1 for GlobalTheory.HeckeIso.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:33.04732+00:00
-- url     : https://prove2.me/submissions/b25b5a09-8255-4fcd-b0db-d80f14ee4113

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y) {S : Submodule ℂ V} (hS : Irr ρ S) (d : Module.End ℂ V)
    (hdB : ∀ y ∈ B, ∀ s, d (ρ y s) = ρ y (d s)) (T : Submodule ℂ V) (hT : T ≤ S) (hT0 : T ≠ ⊥)
    (hTA : ∀ x ∈ A, ∀ t ∈ T, ρ x t ∈ T) (hdT : ∀ t ∈ T, d t = 0) : ∀ s ∈ S, d s = 0 := by
  let Y : Submodule ℂ V :=
    { carrier := {s | s ∈ S ∧ ∀ x ∈ A, d (ρ x s) = 0}
      zero_mem' := ⟨S.zero_mem, fun x _ => by simp⟩
      add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
      smul_mem' := fun c a ha => ⟨S.smul_mem c ha.1, fun x hx => by simp [ha.2 x hx]⟩ }
  have hTY : T ≤ Y := fun t ht => ⟨hT ht, fun x hx => hdT _ (hTA x hx t ht)⟩
  rcases hS.simple Y (fun s hs => hs.1) (fun g s hs => ⟨hS.stab g s hs.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hd g
    rw [← rho_mul, ← mul_assoc, hc _ (A.mul_mem hx ha) b hb, rho_mul, hdB b hb, hs.2 _ (A.mul_mem hx ha),
      map_zero]⟩) with h | h
  · exact absurd (le_bot_iff.1 (h ▸ hTY)) hT0
  · intro s hs
    have : s ∈ Y := h ▸ hs
    simpa using this.2 1 A.one_mem
end GlobalTheory.HeckeIso
