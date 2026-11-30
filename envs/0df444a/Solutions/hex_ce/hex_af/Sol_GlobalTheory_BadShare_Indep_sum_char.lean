-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.sum_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:29.125919+00:00
-- url     : https://prove2.me/submissions/4f2f38c2-c17d-41b6-aa74-4f4dbdef360f

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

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
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (d : Fin N → ZMod g) (hd : d ≠ 0) :
    ∑ v : Fin N → ZMod g, ψ (∑ c, d c * v c) = 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hd
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hψ
  have hc' : d c ≠ 0 := hc
  have ht' : ψ t ≠ 1 := by simpa using ht
  have e := Equiv.sum_comp (Equiv.addRight (Pi.single c (t / d c) : Fin N → ZMod g))
    (fun v : Fin N → ZMod g => ψ (∑ c, d c * v c))
  have e2 : ∀ v : Fin N → ZMod g, ψ (∑ c', d c' * (Equiv.addRight (Pi.single c (t / d c) : Fin N → ZMod g) v) c') =
      ψ t * ψ (∑ c, d c * v c) := by
    intro v
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Equiv.coe_addRight, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single c]
    · simp; field_simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [e2, ← Finset.mul_sum] at e
  have : (ψ t - 1) * ∑ v : Fin N → ZMod g, ψ (∑ c, d c * v c) = 0 := by rw [sub_mul, e]; simp
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht')
end GlobalTheory.BadShare.Indep
