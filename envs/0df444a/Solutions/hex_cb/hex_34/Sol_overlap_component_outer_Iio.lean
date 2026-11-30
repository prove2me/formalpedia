-- Prove2me | solution 1 for overlap_component_outer_Iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:33:57.159788+00:00
-- url     : https://prove2.me/submissions/071d1c82-3c0d-4e1b-8be3-5b7f5f3e971b

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_4e.hex_6c.Thm_isOpen_connectedComponentIn_chart
import Theorems.hex_84.hex_04.Thm_image_component_ne_target
import Theorems.hex_77.hex_74.Thm_not_closure_image_subset_target
import Theorems.hex_69.hex_5c.Thm_eq_Ioo_of_closure_not_subset_Iio

set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal) {v : NNReal}
    (hUt : U.target = Iio v)
    (hV : IsConnected V.source)
    (hUV : (U.source \ V.source).Nonempty)
    (hVU : (V.source \ U.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    ∃ p, p < v ∧ U '' connectedComponentIn (U.source ∩ V.source) x = Ioo p v := by
  set S := U.source ∩ V.source with hSdef
  set W := connectedComponentIn S x with hWdef
  set A := U '' W with hAdef
  have hSU : S ⊆ U.source := inter_subset_left
  have hSo : IsOpen S := U.open_source.inter V.open_source
  have hWo : IsOpen W := isOpen_connectedComponentIn_chart U hSU hSo x
  have hWS : W ⊆ S := connectedComponentIn_subset _ _
  have hAo : IsOpen A := U.isOpen_image_of_subset_source hWo (hWS.trans hSU)
  have hAc : IsConnected A :=
    (isConnected_connectedComponentIn_iff.mpr hx).image _
      (U.continuousOn.mono (hWS.trans hSU))
  have hAsub : A ⊆ U.target := by
    rintro y ⟨w, hw, rfl⟩
    exact U.map_source (hSU (hWS hw))
  have hUb : Bornology.IsBounded U.target := by
    rw [hUt]
    have : Iio v = Ico 0 v := by
      ext z
      simp only [mem_Iio, mem_Ico, zero_le, true_and]
    rw [this]
    exact Metric.isBounded_Ico 0 v
  have hAne : A ≠ Iio v := by
    rw [← hUt]
    exact image_component_ne_target U V hUV hx
  have hesc : ¬ closure A ⊆ Iio v := by
    rw [← hUt]
    exact not_closure_image_subset_target U V hUb hV hVU hx
  exact eq_Ioo_of_closure_not_subset_Iio (hUt ▸ hAsub) hAo hAc hAne hesc
