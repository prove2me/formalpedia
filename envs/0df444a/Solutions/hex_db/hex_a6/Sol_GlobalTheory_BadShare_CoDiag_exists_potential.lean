-- Prove2me | solution 1 for GlobalTheory.BadShare.CoDiag.exists_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:17.018868+00:00
-- url     : https://prove2.me/submissions/388bec3b-112f-4f10-961e-541b131d4ca5

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
namespace GlobalTheory.BadShare.CoDiag
theorem _root_.solution {N : ℕ} {A : Type} [Group A] (E : Fin N → Fin N → Prop)
    (hlt : ∀ a b, E a b → a < b) (huniq : ∀ a a' b, E a b → E a' b → a = a') (r : Fin N → A) :
    ∃ t : Fin N → A, ∀ a b, E a b → t b = t a * r a := by
  let F : ∀ b : Fin N, (∀ a, a < b → A) → A := fun b rec =>
    if h : ∃ a, E a b then rec h.choose (hlt _ _ h.choose_spec) * r h.choose else 1
  refine ⟨wellFounded_lt.fix F, fun a b hab => ?_⟩
  have h : ∃ a, E a b := ⟨a, hab⟩
  have ha : h.choose = a := huniq _ _ _ h.choose_spec hab
  rw [WellFounded.fix_eq]
  have : F b (fun y _ => wellFounded_lt.fix F y) = wellFounded_lt.fix F h.choose * r h.choose := dif_pos h
  rw [this, ha]
end GlobalTheory.BadShare.CoDiag
