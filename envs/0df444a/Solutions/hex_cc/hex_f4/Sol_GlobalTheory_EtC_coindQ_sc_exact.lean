-- Prove2me | solution 1 for GlobalTheory.EtC.coindQ_sc_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:33:17.871937+00:00
-- url     : https://prove2.me/submissions/c15305d7-74d4-4f3f-b168-9bc488bf1412

import Mathlib
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_76.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIso
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_EtC_coindQ_map_res
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_EtC_coindQ_sc_f_sec
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_T_etaleSheaf_shortComplex_exact_iff_locally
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution {S : Type} [CommRing S] (φ : R →+* S) (J : Shv R) : (coindQ_sc φ J).Exact := by
  rw [GlobalTheory.T.etaleSheaf_shortComplex_exact_iff_locally]
  intro U b hb
  let b' : (scalarsRes φ).complex.X 0 ⟶ J.obj.obj (op U) := b
  have hb' : (scalarsRes φ).complex.d 1 0 ≫ b' = 0 := hb
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (scalarsRes φ).isColimitCokernelCofork b' hb'
  let c : scalarsMod φ ⟶ J.obj.obj (op U) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (scalarsMod φ)).inv ≫ l
  have hc : coindQ_p φ ≫ c = b' := by
    simp only [c, coindQ_p, Category.assoc, Iso.hom_inv_id_assoc]
    exact hl
  let a : Sec ((restr φ).obj ((coind φ).obj J)) U := (ModuleCat.CoextendScalars.equiv (liftHom φ) _).symm c.hom
  have key : Sec.map (coindQ_sc φ J).f a = b := by
    rw [coindQ_sc_f_sec]
    exact hc
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun V g _ => ⟨Sec.res g a, ?_⟩⟩
  exact (coindQ_map_res _ g _).trans (congrArg (Sec.res g) key)
end GlobalTheory.EtC
