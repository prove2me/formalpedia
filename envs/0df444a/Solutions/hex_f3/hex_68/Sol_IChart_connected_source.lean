-- Prove2me | solution 1 for IChart.connected_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:16.469292+00:00
-- url     : https://prove2.me/submissions/7c149671-32fd-4bf0-b029-d49a76193b46

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
import Theorems.hex_c0.hex_a6.Thm_chart_target_nonempty
import Theorems.hex_4f.hex_6b.Thm_partial_homeo_source_connected_iff_target_connected


set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
namespace IChart
theorem _root_.solution (a : IChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by
  apply (partial_homeo_source_connected_iff_target_connected a.toOpenPartialHomeomorph).mpr
  have hne : a.target.Nonempty := chart_target_nonempty _ h
  rcases a.is_interval with (⟨x, y, hxy⟩ | ⟨x, hx⟩)
  · rw [←hxy] at hne ⊢
    exact isConnected_Ioo (Set.nonempty_Ioo.mp hne)
  · rw [←hx] at hne ⊢
    exact ⟨hne, isPreconnected_Iio⟩
end IChart
