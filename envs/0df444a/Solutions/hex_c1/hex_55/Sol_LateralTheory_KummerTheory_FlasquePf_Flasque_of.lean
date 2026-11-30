-- Prove2me | solution 1 for LateralTheory.KummerTheory.FlasquePf.Flasque_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:11.598004+00:00
-- url     : https://prove2.me/submissions/b9080b34-3ad1-47b1-9d13-3ed1af331f6f

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Theorems.hex_ea.hex_48.Thm_LateralTheory_KummerTheory_FlasquePf_freeGen_res
import Theorems.hex_af.hex_b6.Thm_LateralTheory_KummerTheory_FlasquePf_freeGen_map
import Theorems.hex_95.hex_01.Thm_LateralTheory_KummerTheory_FlasquePf_ofSec_gen
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.FlasquePf
theorem _root_.solution : LateralTheory.KummerTheory.ContCut.Flasque := by
  intro R _ G _ W U a _ t
  let φ := ofSec G t
  let ψ := Injective.factorThru φ ((free R).map (yoneda.map a))
  have hψ : (free R).map (yoneda.map a) ≫ ψ = φ := Injective.comp_factorThru _ _
  refine ⟨(ψ.hom.app (op U)).hom (freeGen R (yoneda.obj U) U (𝟙 U)), ?_⟩
  change (G.obj.map a.op).hom ((ψ.hom.app (op U)).hom _) = t
  have nat := congrArg (fun k => k.hom (freeGen R (yoneda.obj U) U (𝟙 U))) (ψ.hom.naturality a.op)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at nat
  rw [← nat]
  change (ψ.hom.app (op W)).hom (Sec.res a (freeGen R (yoneda.obj U) U (𝟙 U))) = t
  rw [freeGen_res]
  have e : (yoneda.obj U).map a.op (𝟙 U) = (yoneda.map a).app (op W) (𝟙 W) := by simp
  rw [e, ← freeGen_map]
  rw [← ofSec_gen G t]
  exact congrArg (fun k => (k.hom.app (op W)).hom (freeGen R (yoneda.obj W) W (𝟙 W))) hψ
end LateralTheory.KummerTheory.FlasquePf
