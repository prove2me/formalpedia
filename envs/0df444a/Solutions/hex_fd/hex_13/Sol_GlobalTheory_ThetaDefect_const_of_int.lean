-- Prove2me | solution 1 for GlobalTheory.ThetaDefect.const_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:23:51.485249+00:00
-- url     : https://prove2.me/submissions/0ee82d82-935a-4f5d-8bee-eea10413bc2d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolution
import Theorems.hex_64.hex_a8.Thm_GlobalTheory_ThetaDefect_isDiscrete_intRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaDefect
namespace GlobalTheory.ThetaDefect
theorem _root_.solution {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {F : X → ℂ} (hF : ContinuousOn F S) (hint : ∀ x ∈ S, ∃ k : ℤ, F x = k) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : F x = F y :=
  hS.constant_of_mapsTo isDiscrete_intRange hF (fun z hz => by
    obtain ⟨k, hk⟩ := hint z hz
    exact ⟨k, hk.symm⟩) hx hy
end GlobalTheory.ThetaDefect
