-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:54.454466+00:00
-- url     : https://prove2.me/submissions/673e6712-b4d1-4d17-9355-e97bc25abff1

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_12.hex_4c.Thm_PositivityTheory_HtPt_Weilfun_gm_weilUnit
import Theorems.hex_23.hex_2a.Thm_PositivityTheory_HtPt_Weilfun_gm_id_weilUnit
import Theorems.hex_df.hex_41.Thm_PositivityTheory_HtPt_Weilfun_exists_good_at
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T T' : Over S} (r : T' ⟶ T) {x y : T ⟶ G} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (hx' : (r ≫ x) ^ N = 1) (hy' : (r ≫ y) ^ N = 1) :
    weilUnit c N T' (r ≫ x) (r ≫ y) hx' hy' = pullU r.left ⊤ (weilUnit c N T x y hx hy) := by
  refine unit_ext (V := ⊤) fun z _ => ?_
  obtain ⟨J, hJ⟩ := exists_good_at L z
  rw [gm_id_weilUnit c N hx' hy' z hJ, ← gm_weilUnit c N hx hy r z hJ]
  exact ((gm_pull (𝟙 _) r.left z ⊤ trivial _).trans (by rw [Category.id_comp])).symm
end PositivityTheory.HtPt.Weilfun
