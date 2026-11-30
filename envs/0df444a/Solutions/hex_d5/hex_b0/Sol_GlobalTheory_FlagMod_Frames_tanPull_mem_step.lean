-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.tanPull_mem_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:41:53.935454+00:00
-- url     : https://prove2.me/submissions/25ac7c4b-78c1-4dd5-8c16-0b9e38cfa2f6

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_f5.hex_0c.Thm_Formalism_L2_Pj_dualMap_comp
import Theorems.hex_01.hex_cb.Thm_GlobalTheory_FlagMod_dualMap_comp
import Theorems.hex_11.hex_27.Thm_GlobalTheory_FlagMod_tanPull_left
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_FlagMod_tan_ext_left
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod.Frames
theorem _root_.solution (φ : S →+* S') (z : Sp S ⟶ Z) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) {z' : Sp S' ⟶ Z}
    (ez : spMap φ ≫ z = z') {x' : Sp S' ⟶ Y.X} (hx' : z' ≫ π = x') (e : spMap φ ≫ x = x') (σ : E →+* ℂ) (i : ℕ)
    {v : TanM x Y.t.G} (hv : v ∈ F.step z hx σ i) : tanPull φ e v ∈ F.step z' hx' σ i := by
  intro S'' _ ψ x'' e' k z'' ez' hz'' hx''
  have := hv S'' (ψ.comp φ) x'' (by rw [← spMap_comp', Category.assoc, e, e']) k z''
    (by rw [← spMap_comp', Category.assoc, ez, ez']) hz'' hx''
  convert this using 1
  apply tan_ext_left
  rw [tanPull_left, tanPull_left, tanPull_left, dualMap_comp, ← spMap_comp', Category.assoc]
end GlobalTheory.FlagMod.Frames
