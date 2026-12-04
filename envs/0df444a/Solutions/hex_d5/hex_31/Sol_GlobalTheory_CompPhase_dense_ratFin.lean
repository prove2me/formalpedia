-- Prove2me | solution 1 for GlobalTheory.CompPhase.dense_ratFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:03:18.830671+00:00
-- url     : https://prove2.me/submissions/b29c416a-f5af-40ca-a108-5f26b5b8f99d

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_AdeleCharTwist_denseRange_fin
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.CompPhase
theorem _root_.solution : Dense {x : AF F ⊗[F] E | ∃ a : E, sndT F E (x - inclR (F := F) (AF F) a) = 0} := by
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalAddGroup (AF F ⊗[F] E) := IsModuleTopology.topologicalAddGroup (AF F) _
  let B : AddSubgroup (AF F ⊗[F] E) := (inclR (F := F) (E := E) (AF F)).toAddMonoidHom.range ⊔ (sndT F E).toAddMonoidHom.ker
  have hB : ∀ x, x ∈ B.topologicalClosure := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul a x =>
      have hc : Continuous fun a : AF F => a ⊗ₜ[F] x := by
        have : (fun a : AF F => a ⊗ₜ[F] x) = fun a : AF F => a • ((1 : AF F) ⊗ₜ[F] x) := by
          funext a; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this]; fun_prop
      have hd : Dense ((Set.univ : Set (Ainf F)) ×ˢ Set.range (algebraMap F (Af F))) :=
        dense_univ.prod GlobalTheory.AdeleCharTwist.denseRange_fin
      refine map_mem_closure (s := (Set.univ : Set (Ainf F)) ×ˢ Set.range (algebraMap F (Af F))) hc (hd a) ?_
      rintro (b : AF F) ⟨-, c, hc⟩
      refine AddSubgroup.mem_sup.2 ⟨_, ⟨c • x, rfl⟩, (b - algebraMap F (AF F) c) ⊗ₜ[F] x, ?_, ?_⟩
      · show sndA F (b - algebraMap F (AF F) c) ⊗ₜ[F] x = 0
        rw [map_sub, AlgHom.commutes, hc]
        exact (congrArg (· ⊗ₜ[F] x) (sub_self b.2)).trans (TensorProduct.zero_tmul _ _)
      · show (1 : AF F) ⊗ₜ[F] (c • x) + _ = _
        rw [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one, add_sub_cancel]
  refine Dense.mono (s₁ := (B : Set (AF F ⊗[F] E))) (fun x hx => ?_) hB
  obtain ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
  exact ⟨a, (congrArg (sndT F E) (add_sub_cancel_left _ _)).trans hz⟩
end GlobalTheory.CompPhase
