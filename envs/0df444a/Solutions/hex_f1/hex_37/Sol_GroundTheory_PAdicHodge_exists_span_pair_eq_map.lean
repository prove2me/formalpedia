-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_span_pair_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:58.850357+00:00
-- url     : https://prove2.me/submissions/0f5c9f5a-b02d-4896-b953-f34e30357c29

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {R : Type*} [CommRing R] (φ : K[X] →+* R)
    (h : ∀ x : R, x ≠ 0 → ∃ u p, IsUnit u ∧ x = u * φ p) (x y : R) :
    ∃ d : K[X], Ideal.span ({x, y} : Set R) = Ideal.span {φ d} := by
  have h' : ∀ x : R, ∃ p, Ideal.span {x} = Ideal.span {φ p} := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    · obtain ⟨u, p, hu, rfl⟩ := h x hx
      exact ⟨p, Ideal.span_singleton_mul_left_unit hu _⟩
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := h' y
    rw [show ({0, y} : Set R) = insert 0 {y} from rfl, Ideal.span_insert_zero]
    exact ⟨p, hp⟩
  by_cases hy : y = 0
  · subst hy
    obtain ⟨p, hp⟩ := h' x
    rw [Set.pair_comm, show ({0, x} : Set R) = insert 0 {x} from rfl, Ideal.span_insert_zero]
    exact ⟨p, hp⟩
  obtain ⟨u, p, hu, rfl⟩ := h x hx
  obtain ⟨v, p', hv, rfl⟩ := h y hy
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span ({p, p'} : Set K[X]))).principal
  refine ⟨g, ?_⟩
  have e1 : Ideal.span ({u * φ p, v * φ p'} : Set R) = Ideal.map φ (Ideal.span {p, p'}) := by
    rw [Ideal.map_span, Set.image_pair, Ideal.span_insert, Ideal.span_insert,
      Ideal.span_singleton_mul_left_unit hu, Ideal.span_singleton_mul_left_unit hv]
  rw [e1, hg]
  change Ideal.map φ (Ideal.span {g}) = Ideal.span {φ g}
  rw [Ideal.map_span, Set.image_singleton]
end GroundTheory.PAdicHodge
