-- Prove2me | solution 1 for GlobalTheory.RawLift.RealLowRed.realLow_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:36.532288+00:00
-- url     : https://prove2.me/submissions/c5ea0a58-4e2a-4564-91cf-9ad61cf8125c

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealLowestKTypeOfExtremalVectorCase
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_RawLift_RealLowRed_of_ext
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_8c.hex_12.Thm_GlobalTheory_GalLift_ProjLift_holShape_of_overK
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_HolLowOnce_lowSm_and_lowIrr
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.RealLowRed
open Formalism.IndefR.FWT
namespace GlobalTheory.RawLift.RealLowRed
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ (i : Fin D.R.m) (t : T), (∀ μ 𝓕, IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓕 → ∀ v : (∀ ρ, lowT (R.MW i (sg0 D A)) ρ), Formalism.IndefR.FWT.IsExtVec (R.MW i (sg0 D A)) (fun ρ => ((v ρ : (R.MW i (sg0 D A)).sm ρ))) → ∀ w, ∀ u ∈ GinfC (Wc D i),
    thetaIP μ 𝓕 (jointVec R i t v w) (R.ωP i t (1, u) (jointVec R i t v w)) =
      thetaIP μ 𝓕 (jointVec R i t v w) (jointVec R i t v w) *
        ∏ ρ, ⟪((v ρ : (R.MW i (sg0 D A)).sm ρ) : (R.MW i (sg0 D A)).H ρ),
          (R.MW i (sg0 D A)).rep ρ (infMat D.sp.cm.sig (Wc D i).gram (R.θ ρ) u)
            ((v ρ : (R.MW i (sg0 D A)).sm ρ) : (R.MW i (sg0 D A)).H ρ)⟫_ℂ) → RealLow R i t := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hL _ i t hX μ 𝓕 hcv v hv w u hu
  have hs0 : sg0 D A = D.what₂.embLL := sgAt_mk _ R.hv0
  have hσ : GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature.OverK (sg0 D A) := fun x _ =>
    congrArg (fun s : D.what₂.LL →+* ℂ => s (D.embE x)) hs0
  obtain ⟨hLS, hLI⟩ := GlobalTheory.HolLowOnce.lowSm_and_lowIrr D _ _ _ (GlobalTheory.GalLift.ProjLift.holShape_of_overK R i hσ)
  exact of_ext R.θ hL.models.inf (R.MW i (sg0 D A)) hLS hLI (hL.thP.ωP i t) hcv
    (((pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.BV i)
      (onb (R.MW i (sg0 D A))) (R.vP i t)).comp ((R.ioP i).flip w)).compMultilinearMap (PiTensorProduct.tprod ℂ))
    (fun v => hL.thP.pt_theta i t _)
    (fun τ k hk v u hu' => ((hL.thP.ioP i t).2.1 τ k hk v u hu' w).symm)
    (fun v hv' u hu' => hX μ 𝓕 hcv v hv' w u hu') v hv u hu
end GlobalTheory.RawLift.RealLowRed
