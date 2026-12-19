-- Prove2me | solution 1 for DomainRelationships.open_surjections_traceable
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-19T14:21:12.303737+00:00
-- url     : https://prove2.me/submissions/099a9324-8516-4b6a-95f9-ef516f7c870b

import Mathlib
import Definitions.hex_e2.hex_0d.Def_DomainRelationships_Defs

open DomainRelationships
open Set TopologicalSpace

namespace P2MHole01_01118aed
theorem solution (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y)) (h : Function.Surjective (fun z : Z => (z.val).1)) (U : Set X) : Prod.fst '' ((Prod.fst ⁻¹' U) ∩ Z) = U := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_image] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rw [Set.mem_inter_iff, Set.mem_preimage] at hz
    exact hz.1
  · intro hx
    rcases h x with ⟨z, hz⟩
    rw [Set.mem_image]
    refine ⟨z, ?_, ?_⟩
    · rw [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨by simpa [hz] using hx, z.2⟩
    · exact hz
end P2MHole01_01118aed

/-- If the first projection of Z onto X is surjective, then projecting the slice
(fst⁻¹' U) ∩ Z back gives exactly U. -/
-- riskiest
theorem fst_slice_surj (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y))
    (h : Function.Surjective (fun z : Z => (z.val).1)) (U : Set X) :
    Prod.fst '' ((Prod.fst ⁻¹' U) ∩ Z) = U := by
  (first | exact P2MHole01_01118aed.solution X Y Z h U | (apply P2MHole01_01118aed.solution <;> assumption))

namespace P2MHole02_8d14fb0a
theorem solution (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y)) (h : Function.Surjective (fun z : Z => (z.val).2)) (U : Set Y) : Prod.snd '' ((Prod.snd ⁻¹' U) ∩ Z) = U := by
  ext y
  constructor
  · rintro ⟨w, ⟨hU, -⟩, rfl⟩
    exact hU
  · intro hy
    obtain ⟨z, rfl⟩ := h y
    exact ⟨z.val, ⟨⟨hy, z.property⟩, rfl⟩⟩
end P2MHole02_8d14fb0a

/-- If the second projection of Z onto Y is surjective, then projecting the slice
(snd⁻¹' U) ∩ Z back gives exactly U. -/
theorem snd_slice_surj (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y))
    (h : Function.Surjective (fun z : Z => (z.val).2)) (U : Set Y) :
    Prod.snd '' ((Prod.snd ⁻¹' U) ∩ Z) = U := by
  (first | exact P2MHole02_8d14fb0a.solution X Y Z h U | (apply P2MHole02_8d14fb0a.solution <;> assumption))

theorem solution (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (Z : Set (X × Y)) :
    OpenSurjectiveProjections X Y Z → Traceable X Y Z := by
  intro h
  obtain ⟨_, _, hsurj1, hsurj2⟩ := h
  constructor
  · intro U hU
    use Prod.fst ⁻¹' U
    constructor
    · exact IsOpen.preimage continuous_fst hU
    · exact (fst_slice_surj X Y Z hsurj1 U).symm
  · intro U hU
    use Prod.snd ⁻¹' U
    constructor
    · exact IsOpen.preimage continuous_snd hU
    · exact (snd_slice_surj X Y Z hsurj2 U).symm
