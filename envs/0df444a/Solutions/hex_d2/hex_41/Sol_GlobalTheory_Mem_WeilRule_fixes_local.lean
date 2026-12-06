-- Prove2me | solution 1 for GlobalTheory.Mem.WeilRule.fixes_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:41.125613+00:00
-- url     : https://prove2.me/submissions/4697aaeb-3606-4ce7-b549-a50807146b46

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_eb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActOMemLatOOfStab
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepTheta
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetAtUnram
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmEqSelfOfLatticeStable
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
import Definitions.hex_06.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabiliserSubgroupOutsidePlaces
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramifiedStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationRulesHold
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_FinWeilForm_actO_actO_inv
import Theorems.hex_8c.hex_e3.Thm_GlobalTheory_LatStabAct_actO_mem_latO_of_stab
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_Mem_DetUnit_exists_isDetAt_unram
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_Mem_EtaTilde_exists_etaTilde
import Theorems.hex_18.hex_58.Thm_GlobalTheory_Mem_Ksph_exists_subgroup_ksph
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_PlaceModel_coe_latFrame
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_SplitHecke_om_eq_self_of_lattice_stable
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_72.Thm_GlobalTheory_T_weilDatum_fixes_vacuum_nonSplitPlace_unramified
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.Mem.Th GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilRule
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Mem.WeilRule
theorem _root_.solution {S T : HSp D} {χS χT : IdC D} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (H : IsWeilDatumO ψ S T χS χT om) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε)
    (uS : UnramAt ε χS) (uT : UnramAt ε χT) {g : GA D S} {h : GA D T} (hg : g ∈ KsphC S ∅) (hh : h ∈ KsphC T ∅)
    (sg : SuppPl ε S g) (sh : SuppPl ε T h) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hv : ∀ u ∈ latO S T (L0c D S) (L0c D T) (fun w => w = v), heisO ψ S T u f = f) : om (g, h) f = f := by
  obtain ⟨KS, hKS, -⟩ := GlobalTheory.Mem.Ksph.exists_subgroup_ksph D S ∅
  obtain ⟨KT, hKT, -⟩ := GlobalTheory.Mem.Ksph.exists_subgroup_ksph D T ∅
  have hg' : g⁻¹ ∈ KsphC S ∅ := by rw [← hKS] at hg ⊢; exact KS.inv_mem hg
  have hh' : h⁻¹ ∈ KsphC T ∅ := by rw [← hKT] at hh ⊢; exact KT.inv_mem hh
  by_cases hs : ∃ e : AE D, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨e, he, heq⟩ := hs
    obtain ⟨x, hx, hx1⟩ := GlobalTheory.Mem.DetUnit.exists_isDetAt_unram D S ε e he heq g hg
    obtain ⟨y, hy, hy1⟩ := GlobalTheory.Mem.DetUnit.exists_isDetAt_unram D T ε e he heq h hh
    have he' : cA D e * cA D e = cA D e := by rw [← map_mul, he.1]
    have heε : algebraMap (AF D.host.F) (AE D) ε * e = e := by rw [← heq]; linear_combination he.1 + he.2.1
    have heε' : algebraMap (AF D.host.F) (AE D) ε * cA D e = cA D e := by rw [← heq]; linear_combination he' + he.2.1
    refine GlobalTheory.SplitHecke.om_eq_self_of_lattice_stable D ψ S T χS χT om H e he g h (fun i j => by rw [heq]; exact sg i j)
      (fun i j => by rw [heq]; exact sh i j) x y hx hy (by rw [splitFacO, hx1 _ uT, hy1 _ uS, inv_one, mul_one])
      (GlobalTheory.LatStabAct.actO_mem_latO_of_stab D S T _ hg' _ hh' _) f hf fun u hu hh => hv u ?_
    rcases hh with hh | hh
    · have := (GlobalTheory.PlaceModel.idem_smul_mem hε he.1 heε hu).1
      rwa [show e • u = u from Matrix.ext hh] at this
    · have := (GlobalTheory.PlaceModel.idem_smul_mem hε he' heε' hu).1
      rwa [show cA D e • u = u from Matrix.ext hh] at this
  · obtain ⟨η, e1, e2, e3, e4⟩ := GlobalTheory.Mem.EtaTilde.exists_etaTilde D
    have k := GlobalTheory.T.weilDatum_fixes_vacuum_nonSplitPlace_unramified D ψ H.std S T _ _ (GlobalTheory.PlaceModel.isSelfDualC_latFrame S) (GlobalTheory.PlaceModel.isSelfDualC_latFrame T)
      χS χT om ⟨η, e1, e4, e3, e2⟩ H v ε ⟨hε, hs⟩ uS uT g h sg sh
    rw [GlobalTheory.PlaceModel.coe_latFrame, GlobalTheory.PlaceModel.coe_latFrame] at k
    refine k (fun u => ⟨GlobalTheory.LatStabAct.actO_mem_latO_of_stab D S T _ hg _ hh _ u, fun hu => ?_⟩) f hf hv
    have := GlobalTheory.LatStabAct.actO_mem_latO_of_stab D S T _ hg' _ hh' _ _ hu
    have e := GlobalTheory.AdelicLatMove.actO_actO_inv S T g⁻¹ h⁻¹ u
    rw [inv_inv, inv_inv] at e
    rwa [e] at this
end GlobalTheory.Mem.WeilRule
