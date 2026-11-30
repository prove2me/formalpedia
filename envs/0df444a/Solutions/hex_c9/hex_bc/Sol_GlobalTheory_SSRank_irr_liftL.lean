-- Prove2me | solution 1 for GlobalTheory.SSRank.irr_liftL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:28.000055+00:00
-- url     : https://prove2.me/submissions/934b7264-7dc6-44f2-b47a-bb6414a137ab

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_59.hex_a7.Thm_GlobalTheory_SSRank_span_image_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {k : Type} [Field k] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution (L : List (Σ m : ℕ, Γ →* GL (Fin m) k)) (hL : ∀ p ∈ L, 1 ≤ p.1 ∧ AbsIrrSub p.2 ⊤) :
    ∀ p ∈ liftL L, 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤ := by
  intro p hp
  rw [liftL, List.mem_map] at hp
  refine hp.elim fun a ha => ?_
  rw [← ha.2]
  refine ⟨(hL a ha.1).1, ?_⟩
  have h := (hL a ha.1).2
  unfold AbsIrrSub at h
  rw [span_image_top] at h
  exact h
end GlobalTheory.SSRank
