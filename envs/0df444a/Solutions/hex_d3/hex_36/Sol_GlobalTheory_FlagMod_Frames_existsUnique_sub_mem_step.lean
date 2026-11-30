-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.existsUnique_sub_mem_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:24.608816+00:00
-- url     : https://prove2.me/submissions/cd3e6f00-2817-4967-8445-39b653eba8b7

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_47.hex_f1.Thm_GlobalTheory_FlagMod_existsUnique_sub_mem_initSpan
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_FlagMod_Frames_step_eq
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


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
theorem _root_.solution (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x)
    (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) :
    F.vecAt k z hz hx σ i ∈ F.step z hx σ (i + 1) ∧
      ∀ w ∈ F.step z hx σ (i + 1), ∃! a : S, w - a • F.vecAt k z hz hx σ i ∈ F.step z hx σ i := by
  rw [F.step_eq k z hz, F.step_eq k z hz]
  exact ⟨Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩,
    fun w hw => existsUnique_sub_mem_initSpan (F.linearIndependent_vecAt k z hz hx σ) i hw⟩
end GlobalTheory.FlagMod.Frames
