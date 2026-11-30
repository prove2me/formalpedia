-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.compr_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:22.721991+00:00
-- url     : https://prove2.me/submissions/72dc2895-1110-428c-8b0b-28e91894098e

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Theorems.hex_59.hex_0f.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_map_iotaG
import Theorems.hex_79.hex_81.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_compr_compr
import Theorems.hex_fa.hex_2c.Thm_GroundTheory_Automorphic_ArchWhittaker_compr_iotaG
import Theorems.hex_b2.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_iotaG_kMat
import Theorems.hex_aa.hex_55.Thm_GroundTheory_Automorphic_ArchWhittaker_iotaG_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (j : ℤ) (g h : FiltrationCocycleLiftCriterion) : compr σ j g * compr σ j h = compr σ j h * compr σ j g := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [Submodule.coe_inner, Submodule.coe_inner, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, inner_compr_compr, ← compr_iotaG σ j h, ← compr_iotaG σ j g,
    inner_compr_compr]
  congr 1
  congr 1; funext θ
  rw [← inner_map_iotaG σ v.2 w.2 (g * kMat θ * h), iotaG_mul, iotaG_mul, iotaG_kMat, mul_assoc]
end GroundTheory.Automorphic.ArchWhittaker
