-- Prove2me | solution 1 for OpenPartialHomeomorph.image_connectedComponentIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:26:42.656261+00:00
-- url     : https://prove2.me/submissions/6c1e452f-dac6-493f-a4dd-d9c531520e9f

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer

set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
namespace OpenPartialHomeomorph
theorem _root_.solution
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source)
    {x : X} (hx : x ∈ S) :
    φ '' connectedComponentIn S x = connectedComponentIn (φ '' S) (φ x) := by
  have hST : φ '' S ⊆ φ.target := by
    rintro y ⟨z, hz, rfl⟩
    exact φ.map_source (hS hz)
  apply subset_antisymm
  · have hW : IsConnected (connectedComponentIn S x) :=
      isConnected_connectedComponentIn_iff.mpr hx
    have hWS : connectedComponentIn S x ⊆ S := connectedComponentIn_subset S x
    have himg : IsConnected (φ '' connectedComponentIn S x) :=
      hW.image _ (φ.continuousOn.mono (hWS.trans hS))
    apply himg.isPreconnected.subset_connectedComponentIn
    · exact ⟨x, mem_connectedComponentIn hx, rfl⟩
    · exact image_mono hWS
  · have hW' : IsConnected (connectedComponentIn (φ '' S) (φ x)) :=
      isConnected_connectedComponentIn_iff.mpr ⟨x, hx, rfl⟩
    have hW'T : connectedComponentIn (φ '' S) (φ x) ⊆ φ '' S :=
      connectedComponentIn_subset _ _
    have hsymm : IsConnected (φ.symm '' connectedComponentIn (φ '' S) (φ x)) :=
      hW'.image _ (φ.symm.continuousOn.mono (hW'T.trans hST))
    have hsub : φ.symm '' connectedComponentIn (φ '' S) (φ x)
        ⊆ connectedComponentIn S x := by
      apply hsymm.isPreconnected.subset_connectedComponentIn
      · exact ⟨φ x, mem_connectedComponentIn ⟨x, hx, rfl⟩, φ.left_inv (hS hx)⟩
      · calc φ.symm '' connectedComponentIn (φ '' S) (φ x)
            ⊆ φ.symm '' (φ '' S) := image_mono hW'T
          _ = S := φ.toPartialEquiv.symm_image_image_of_subset_source hS
    calc connectedComponentIn (φ '' S) (φ x)
        = φ '' (φ.symm '' connectedComponentIn (φ '' S) (φ x)) :=
          (φ.toPartialEquiv.image_symm_image_of_subset_target (hW'T.trans hST)).symm
      _ ⊆ φ '' connectedComponentIn S x := image_mono hsub
end OpenPartialHomeomorph
