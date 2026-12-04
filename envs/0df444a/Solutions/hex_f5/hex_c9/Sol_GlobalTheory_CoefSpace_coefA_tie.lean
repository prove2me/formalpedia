-- Prove2me | solution 1 for GlobalTheory.CoefSpace.coefA_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:54:42.740983+00:00
-- url     : https://prove2.me/submissions/d04662a0-45e2-4c39-8e0b-ef49d9f8119e

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Theorems.hex_74.hex_52.Thm_GlobalTheory_CoefSpace_embLL_labLL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_e1.Thm_GlobalTheory_CoefSpace_bcVV_indep
import Theorems.hex_a4.hex_d9.Thm_GlobalTheory_CoefSpace_bcVV_span
import Theorems.hex_62.hex_07.Thm_GlobalTheory_CoefSpace_map_actP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
  Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable (lam : D.what₂.Tau → DomWeight V.rank) (B : D.what₂.Tau → GL (Fin V.rank) ℂ)
variable {θ V}
namespace GlobalTheory.CoefSpace
theorem _root_.solution (hθ : IsInfFam θ) :
    Bridge.CoefMapTie V (coefA θ V lam B).coef (bcVV D.what₂.embLL lam) (rhoV (labLL D) lam) := by
  refine ⟨fun γ γE hγ v => Subtype.ext ?_, bcVV_indep _ lam, bcVV_span _ lam⟩
  have e : infGL θ V γ = fun τ => Formalism.UG.bc D.what₂.embLL (embGL (labLL D) γE τ) := by
    funext τ
    refine Units.ext (Matrix.ext fun a b => ?_)
    have h1 : ((matHom V (γ : GA D V)).1 a b) = incA D (γE.1 a b) := by
      rw [show matHom V (γ : GA D V) = _ from hγ]
      rfl
    show θ τ (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)
      ((matHom V (γ : GA D V)).1 a b)) = D.what₂.embLL (labLL D τ (γE.1 a b))
    rw [h1, embLL_labLL, ← (hθ τ).1]
    exact congrArg (θ τ) ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl))
  show MvPolynomial.map D.what₂.embLL (actP lam (embGL (labLL D) γE) v.1) =
    actP lam (infGL θ V γ) (MvPolynomial.map D.what₂.embLL v.1)
  rw [map_actP, e]
end GlobalTheory.CoefSpace
