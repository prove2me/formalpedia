-- Prove2me | solution 1 for PositivityTheory.Xgn.PointOverExistence.aeval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:27.602229+00:00
-- url     : https://prove2.me/submissions/f5abbe00-a5d5-4afd-a8a8-a2d867e0e33d

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_11.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
import Theorems.hex_0a.hex_58.Thm_PositivityTheory_Xgn_PointOverExistence_scale
import Theorems.hex_4e.hex_23.Thm_P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
import Theorems.hex_f7.hex_81.Thm_PositivityTheory_Xgn_PointOverExistence_cone_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.PointOverExistence
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace PositivityTheory.Xgn.PointOverExistence
theorem _root_.solution {y : (Σ k, ι k) → Ω} {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d)
    (hn : g ∉ mCoordIdeal y) : aeval y g ≠ 0 := by
  intro h0
  apply hn
  have h := scale (S := MvPolynomial K Ω) (fun k => X k) (fun p => C (y p)) hg
  rw [← map_aeval' (C : Ω →+* MvPolynomial K Ω) y g, h0, map_zero, mul_zero] at h
  show mConeMap y g = 0
  rw [cone_eq, h]
end PositivityTheory.Xgn.PointOverExistence
