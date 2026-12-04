-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.fill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:50.444416+00:00
-- url     : https://prove2.me/submissions/c371ce60-683b-4fe2-a8a7-fcb5fc119116

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution (hD : GlRel N D) (x : W) (hZ : ∀ c < N, D c c x = 0) (hup : ∀ k, k + 1 < N → D k (k + 1) x = 0)
    (hdown : ∀ k, k + 1 < N → D (k + 1) k x = 0) : ∀ c < N, ∀ d < N, D c d x = 0 := by
  have key : ∀ n c, c + n + 1 < N → D c (c + n + 1) x = 0 ∧ D (c + n + 1) c x = 0 := by
    intro n
    induction n with
    | zero => intro c hc; exact ⟨hup c hc, hdown c hc⟩
    | succ n ih =>
      intro c hc
      obtain ⟨ih1, ih2⟩ := ih c (by omega)
      have e : c + (n + 1) + 1 = c + n + 1 + 1 := by omega
      rw [e] at hc ⊢
      have e1 := hD c (c + n + 1) (c + n + 1) (c + n + 1 + 1) (by omega) (by omega) (by omega) hc
      rw [if_pos rfl, if_neg (by omega), sub_zero] at e1
      have e2 := hD (c + n + 1 + 1) (c + n + 1) (c + n + 1) c hc (by omega) (by omega) (by omega)
      rw [if_pos rfl, if_neg (by omega), sub_zero] at e2
      constructor
      · rw [← e1, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hup _ hc, ih1, map_zero,
          map_zero, sub_zero]
      · rw [← e2, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hdown _ hc, ih2, map_zero,
          map_zero, sub_zero]
  intro c hc d hd
  rcases lt_trichotomy c d with h | rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n, d = c + n + 1 := ⟨d - c - 1, by omega⟩
    exact (key n c hd).1
  · exact hZ c hc
  · obtain ⟨n, rfl⟩ : ∃ n, c = d + n + 1 := ⟨c - d - 1, by omega⟩
    exact (key n d hc).2
end GlobalTheory.LeviCut.GridProof
