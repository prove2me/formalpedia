-- Prove2me | solution 1 for SpherePackingBeyond.constant_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:47:51.550446+00:00
-- url     : https://prove2.me/submissions/7f30ff50-bb27-4e66-ba78-9dd3efa5016c

import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Definitions.hex_6a.hex_34.Def_SpherePacking
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Metric Filter
open scoped ENNReal

set_option autoImplicit false

private theorem unit_density_eq {d : ℕ} (S : SpherePacking d) (h : S.separation = 2) :
    upperDensity S.centers = S.upperPackingDensity := by
  have hregion : (⋃ x ∈ S.centers, ball x 1) = S.occupiedBallRegion := by
    ext z
    simp only [SpherePacking.occupiedBallRegion, h, show (2 : ℝ) / 2 = 1 by norm_num,
      Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hzx⟩
      exact ⟨⟨x, hx⟩, hzx⟩
    · rintro ⟨x, hzx⟩
      exact ⟨x, x.property, hzx⟩
  unfold upperDensity SpherePacking.upperPackingDensity SpherePacking.densityInsideRadius
  rw [hregion]

private theorem rescale_density_eq {d : ℕ} (S : SpherePacking d) {c : ℝ} (hc : 0 < c) :
    (S.rescaleConfiguration hc).upperPackingDensity = S.upperPackingDensity := by
  unfold SpherePacking.upperPackingDensity
  calc
    _ = limsup (fun r : ℝ => S.densityInsideRadius (r / c)) atTop := by
      congr 1
      funext r
      exact SpherePacking.rescale_local_packing_density_radius (S := S) hc (R := r)
    _ = _ := by
      change limsup (S.densityInsideRadius ∘ fun r : ℝ => r / c) atTop = _
      rw [limsup_comp, map_div_atTop_eq _ hc]

theorem solution (d : ℕ) : spherePackingConstant d = SpherePackingConstant d := by
  unfold spherePackingConstant SpherePackingConstant
  apply le_antisymm
  · refine iSup_le fun C => iSup_le fun hC => ?_
    let S : SpherePacking d :=
      { centers := C
        separation := 2
        separation_pos := by norm_num
        centers_dist := by
          intro x y hxy
          exact hC x.property y.property (fun hh => hxy (Subtype.ext hh)) }
    rw [show upperDensity C = S.upperPackingDensity from unit_density_eq S rfl]
    exact le_iSup (fun P : SpherePacking d => P.upperPackingDensity) S
  · refine iSup_le fun S => ?_
    let c : ℝ := 2 / S.separation
    have hc : 0 < c := div_pos (by norm_num) S.separation_pos
    let T := S.rescaleConfiguration hc
    have hT : T.separation = 2 := by
      change (2 / S.separation) * S.separation = 2
      exact div_mul_cancel₀ _ S.separation_pos.ne'
    have hpack : IsUnitPacking T.centers := by
      intro x hx y hy hxy
      simpa only [hT] using T.distinct_centers_separation_bound x y hx hy hxy
    rw [← rescale_density_eq S hc, ← unit_density_eq T hT]
    exact le_iSup_of_le T.centers (le_iSup_of_le hpack le_rfl)
