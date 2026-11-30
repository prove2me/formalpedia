-- Prove2me | solution 1 for GlobalTheory.intertwining_peel_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:01.841887+00:00
-- url     : https://prove2.me/submissions/442620e1-8ebf-460b-8f1f-de174fc07a0d

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction
import Theorems.hex_4a.hex_bb.Thm_GlobalTheory_intertwining_peel_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Representation
namespace GlobalTheory
theorem _root_.solution {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V)
    (σ : Representation ℂ H U) (θ : Representation ℂ H Y) {ι : Type}
    (E : ι → ρ.IntertwiningMap σ) (S : Subrepresentation ρ)
    (φ : S.toRepresentation.IntertwiningMap θ) (T : Finset ι) :
    ∀ (R : Subrepresentation ρ) (s : S.toSubmodule), (s : V) ∈ R.toSubmodule → φ s ≠ 0 →
      (∀ v ∈ R.toSubmodule, (∀ i ∈ T, E i v = 0) → v = 0) →
      ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro R s hsR hs hinj
    exfalso
    have h0 : (s : V) = 0 := hinj _ hsR (by simp)
    have : s = 0 := Subtype.ext h0
    exact hs (by rw [this, map_zero])
  | insert j T hj ih =>
    intro R s hsR hs hinj
    by_cases hA : ∃ t : S.toSubmodule, (t : V) ∈ R.toSubmodule ∧ E j t = 0 ∧ φ t ≠ 0
    · obtain ⟨t, htR, htE, htφ⟩ := hA
      refine ih (R ⊓ (E j).ker) t ⟨htR, htE⟩ htφ ?_
      rintro v ⟨hvR, hvE⟩ hv
      refine hinj v hvR ?_
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hvE
      · exact hv i hi
    · push_neg at hA
      exact intertwining_peel_factor ρ σ θ (E j) R S φ s hsR hs (fun t htR htE => hA t htR htE)
end GlobalTheory
