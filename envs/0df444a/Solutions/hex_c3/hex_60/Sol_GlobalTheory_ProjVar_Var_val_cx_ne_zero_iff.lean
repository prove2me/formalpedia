-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.val_cx_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:52:56.456407+00:00
-- url     : https://prove2.me/submissions/0b8ac845-175b-47dd-b1ed-359be2af3a3f

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_d3.hex_bf.Thm_GlobalTheory_ProjVar_Var_evStalk_ne_zero_iff
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_ProjVar_Var_regC_of_val_ne_zero
import Theorems.hex_9a.hex_1b.Thm_GlobalTheory_ProjVar_Var_hasVal_cx_stalk
import Theorems.hex_45.hex_e5.Thm_GlobalTheory_ProjVar_Var_regC_cx_iff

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
variable {Y σ}
variable {y : Y.pts σ} {f f' : Y.FnC σ} {c c' : ℂ}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {g : Y.Fn} : val y (Y.cx σ g) ≠ 0 ↔ UnitAt (base y) g := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (regC_cx_iff (y := y)).1 (regC_of_val_ne_zero h)
    rw [(hasVal_cx_stalk (y := y) a).val_eq] at h
    exact ⟨a, (evStalk_ne_zero_iff a).1 h, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [(hasVal_cx_stalk (y := y) a).val_eq]
    exact (evStalk_ne_zero_iff a).2 ha
end GlobalTheory.ProjVar.Var
