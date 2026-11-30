-- Prove2me | solution 1 for GlobalTheory.T.local_ring_point_finite_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:45.412084+00:00
-- url     : https://prove2.me/submissions/1f7c05da-c714-4792-9543-b049d488c9c9

import Mathlib
import Definitions.hex_3c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescent
import Mathlib
import Definitions.hex_69.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescentStatement
import Theorems.hex_9f.hex_21.Thm_GlobalTheory_spec_local_point_descends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [Algebra.FiniteType ℤ R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] {T : Type} [CommRing T] [IsLocalRing T] (v : Spec (CommRingCat.of T) ⟶ X), ∃ s : Finset T, ∀ (S : Type) [CommRing S] (φ : S →+* T), Function.Injective φ → (↑s : Set T) ⊆ Set.range φ → ∃ w : Spec (CommRingCat.of S) ⟶ X, Spec.map (CommRingCat.ofHom φ) ≫ w = v := by
  first | exact @GlobalTheory.spec_local_point_descends | exact GlobalTheory.spec_local_point_descends | (intros; apply GlobalTheory.spec_local_point_descends <;> assumption)
end _root_.GlobalTheory.T
