-- Prove2me | solution 2 for GlobalTheory.CarriedPart.exists_good_eigenform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:13.211835+00:00
-- url     : https://prove2.me/submissions/55cedae2-5b28-47b0-8d6a-a2c9a2e6c884

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_02.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjointStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodFormsBaseLevelIffGoodProjection
import Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodForms
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_59.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodRationalEigenformHittingCarriedPart
import Theorems.hex_30.hex_4a.Thm_GlobalTheory_CarriedPart_opAll_mem_goodR
import Theorems.hex_6c.hex_d0.Thm_GlobalTheory_CarriedPart_witness_real
import Theorems.hex_57.hex_92.Thm_GlobalTheory_CarriedPart_adjoint_mem_span
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_DIV_InertDat3_splitOver_opAll
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_95.hex_13.Thm_GlobalTheory_GalLift_Transl_lifts
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_T_heckeCharacterisation_places_of_weakCharacterisation
import Theorems.hex_b6.hex_3b.Thm_GlobalTheory_T_parts_eq_of_same_eigensystem_thetaAdjoint
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CarriedPart
variable {D : D7}
set_option maxHeartbeats 4000000
namespace GlobalTheory.CarriedPart
theorem _root_.solution : HoweUnram → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), GlobalTheory.Chain.LiftInteg D → R.WeakCharacterisation F → R.toRealDat.ExAt → SchurAll R.toRealDat → InertJunk A3 → ∀ s, A3.fam3.Ok3 s → GoodGeneric A3.A.X F.P0 F.ψ0⁻¹ → R.toRealDat.LUnif → R.PGUnit F → R.PGEquiv F → R.PLevW F → R.PThmA → (0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0) → ∀ j pl cV cW, LiftDict R j A3.A.μ0 pl cV cW → ∀ p c, R.Carries p c → R.Wc' j c ≠ ⊥ → ∃ (sy : (A3.liftI j A3.A.μ0).OpIx → D.what₂.LL) (x : (A3.A.fam.L j A3.A.μ0).S.Forms), x ∈ BlockGood.goodR (A3.A.fam.L j A3.A.μ0) (A3.A.fam.lvlA F.P0 F.ψ0) ∧ (∀ i, (A3.liftI j A3.A.μ0).opAll i x = sy i • x) ∧ R.thG j A3.A.μ0 (R.jV j A3.A.μ0 x) ∈ R.Wc' j c ∧ R.thG j A3.A.μ0 (R.jV j A3.A.μ0 x) ≠ 0 ∧ labW j pl cW c = fun i => D.what₂.embLL (sy i) := by
  intro hHowe D G _ _ Pl0 I0 T A3 Ks _ _ _ R F hLI hC hEx hSch hJunk s hOk hGG hLU hGU hGE hLW hThA hPos j pl cV cW hDict p c hCar hne
  have hcore := GlobalTheory.T.heckeCharacterisation_places_of_weakCharacterisation R F hC
  have hCore := hcore.1 hEx
  have hSF := hcore.2.1
  have hWeq := hcore.2.2.2.2.2.1
  have hirr : ∀ χ ∈ A3.A.X, IsAbsIrrChar χ := hOk.ok2.irr
  have hB : (A3.A.fam.L j A3.A.μ0).Ok s := hOk.ok2.lifts j A3.A.μ0
  have hLi : (A3.liftI j A3.A.μ0).Ok3 := hOk.lifts j A3.A.μ0
  have hsep : ∀ c c', ∀ w ∈ Wcc R.toRealDat R.SF j c, ∀ w' ∈ Wcc R.toRealDat R.SF j c',
      LinearMap.adjoint (R.thG j A3.A.μ0) w ≠ 0 → LinearMap.adjoint (R.thG j A3.A.μ0) w' ≠ 0 →
      labW j pl cW c = labW j pl cW c' → Wcc R.toRealDat R.SF j c = Wcc R.toRealDat R.SF j c' := by
    intro c c' w hw w' hw' h1 h2 h3
    have h4 := GlobalTheory.T.parts_eq_of_same_eigensystem_thetaAdjoint hHowe R F hLI hC hEx hSch hJunk hirr j pl cV cW hDict c c' w (by rw [hWeq]; exact hw) w'
      (by rw [hWeq]; exact hw') h1 h2 h3
    rw [hWeq, hWeq] at h4
    exact h4
  have hne' : Wcc R.toRealDat R.SF j c ≠ ⊥ := by rw [← hWeq]; exact hne
  have hlam : ∃ l : ℂ, l ≠ 0 ∧ ∀ w ∈ Wcc R.toRealDat R.SF j c,
      R.thG j A3.A.μ0 (LinearMap.adjoint (R.thG j A3.A.μ0) w) = l • w := by
    refine ⟨((R.lam3 j A3.A.μ0 p A3.A.v0 : ℝ) : ℂ), by exact_mod_cast (hPos.2 j A3.A.μ0 p).ne', fun w hw => ?_⟩
    refine hThA j A3.A.μ0 p w ?_
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hCar (by rw [hWeq]; exact hw))
  have key := witness_real R.toRealDat F.lv2 hCore hSch hirr hGG R.SF hSF j (A3.liftI j A3.A.μ0).opAll pl cV cW hDict.good
    hDict.mat hDict.op hLi.comm (InertDat3.splitOver_opAll _ hB hLi)
    (BlockGood.goodR (A3.A.fam.L j A3.A.μ0) (A3.A.fam.lvlA F.P0 F.ψ0)) (fun i x hx => opAll_mem_goodR _ hB hLi _ i hx)
    hsep c hne' (fun w hw => adjoint_mem_span R F hOk hC hLU hGU hGE hLW j w hw) hlam
  refine Exists.elim key fun sy hsy => Exists.elim hsy fun x hx => ⟨sy, x, hx.1, hx.2.1, ?_, hx.2.2.2.1, hx.2.2.2.2⟩
  rw [hWeq]
  exact hx.2.2.1
end GlobalTheory.CarriedPart
