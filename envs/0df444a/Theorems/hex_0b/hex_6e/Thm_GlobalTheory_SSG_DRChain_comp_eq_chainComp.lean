-- Prove2me | Theorems.hex_0b.hex_6e.Thm_GlobalTheory_SSG_DRChain_comp_eq_chainComp
-- name    : GlobalTheory.SSG.DRChain.comp_eq_chainComp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:29.44547+00:00
-- url     : https://prove2.me/theorems/0b6ea324-dbbd-5dd8-b5b7-eb35d8c2db84
-- title:
--   DRChain: comp eq chain Comp
-- statement:
--   The DRChain construction uses the comp eq chain Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimPullTensorPull.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimPullTensorPull.lean#L47-L47

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
import Definitions.hex_cc.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimPullTensorPull
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped NumberField TensorProduct
open GlobalTheory.Cris DividedPowers
attribute [local instance] Over.cartesianMonoidalCategory
universe u
open GlobalTheory GlobalTheory.SSG
attribute [instance] DRChain.acg DRChain.mod
open GlobalTheory.SSG.DRChain
variable {C : Type} [CommRing C] {n : ℕ}

theorem GlobalTheory.SSG.DRChain.comp_eq_chainComp (X : DRChain.{0} C n) : X.comp = chainComp X.f := by sorry
