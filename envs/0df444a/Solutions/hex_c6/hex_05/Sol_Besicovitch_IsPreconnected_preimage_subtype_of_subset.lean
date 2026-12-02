-- Prove2me | solution 1 for Besicovitch.IsPreconnected.preimage_subtype_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:16.665405+00:00
-- url     : https://prove2.me/submissions/961979b2-741c-4636-b2dd-9f6e18cdd2ff

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
namespace Besicovitch
namespace IsPreconnected
theorem _root_.solution {X : Type*} [TopologicalSpace X]
    {A Q : Set X} (hA : IsPreconnected A) (hAQ : A ⊆ Q) :
    IsPreconnected ((↑) ⁻¹' A : Set Q) := by
  let inclusion : A → Q := fun x ↦ ⟨x, hAQ x.2⟩
  have hinclusion : Topology.IsInducing inclusion :=
    Topology.IsInducing.subtypeVal.codRestrict fun x : A ↦ hAQ x.2
  have himage : inclusion '' (univ : Set A) = (↑) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  rw [← himage, hinclusion.isPreconnected_image]
  letI : PreconnectedSpace A := Subtype.preconnectedSpace hA
  exact isPreconnected_univ
end IsPreconnected
end Besicovitch
