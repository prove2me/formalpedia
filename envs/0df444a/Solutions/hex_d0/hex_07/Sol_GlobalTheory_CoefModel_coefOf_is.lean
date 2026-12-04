-- Prove2me | solution 1 for GlobalTheory.CoefModel.coefOf_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:15:48.368158+00:00
-- url     : https://prove2.me/submissions/b87697e2-0189-4269-9958-10e9cb5c944f

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_CoefModel_eq_bot_or_top
import Theorems.hex_43.hex_78.Thm_GlobalTheory_CoefModel_inner_toHilb
import Theorems.hex_cb.hex_c6.Thm_GlobalTheory_CoefModel_nontrivial_Hilb
import Theorems.hex_96.hex_36.Thm_GlobalTheory_CoefModel_rhoH_toHilb
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_CoefModel_continuous_rhoH
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_9c.hex_6a.Thm_Formalism_L2_DIV_pairInv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix ComplexOrder
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefModel
variable {D : D7}
namespace GlobalTheory.CoefModel
theorem _root_.solution {V : HSp D} (lam : D.what₂.Tau → DomWeight V.rank)
    {G : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} (hG : ∀ τ, (G τ).PosDef)
    (A : GA D V →* (D.what₂.Tau → GL (Fin V.rank) ℂ)) (h1 : ∀ h ∈ GfC V, A h = 1)
    (h2 : ∀ h τ, (A h τ : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * G τ * A h τ = G τ)
    (h3 : ∀ τ, Continuous fun h => (A h τ : Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (h4 : ∀ g : D.what₂.Tau → GL (Fin V.rank) ℂ,
      (∀ τ, (g τ : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * G τ * g τ = G τ) → ∃ h, A h = g) :
    (coefOf lam hG A).Is := by
  refine ⟨fun h hh => ?_, fun h x y => ?_, continuous_rhoH lam hG A h3, nontrivial_Hilb lam hG, fun U hU => ?_⟩
  · show rhoH lam hG (A h) = 1
    rw [h1 h hh, map_one]
  · obtain ⟨x, rfl⟩ := (toHilb lam hG).surjective x
    obtain ⟨y, rfl⟩ := (toHilb lam hG).surjective y
    show inner ℂ (rhoH lam hG (A h) _) (rhoH lam hG (A h) _) = _
    rw [rhoH_toHilb, rhoH_toHilb, inner_toHilb]
    exact pairInv ℂ _ _ lam G (A h) (h2 h) x y
  · have h := eq_bot_or_top lam hG (Submodule.comap (toHilb lam hG).toLinearMap U) fun g hg x hx => by
      obtain ⟨h, rfl⟩ := h4 g hg
      have := hU h ⟨_, hx, rfl⟩
      exact (congrArg (· ∈ U) (rhoH_toHilb lam hG (A h) x)).mp this
    refine h.imp (fun e => ?_) fun e => ?_
    · exact Submodule.comap_injective_of_surjective (toHilb lam hG).surjective
        (e.trans (LinearEquiv.ker (toHilb lam hG)).symm)
    · exact Submodule.comap_injective_of_surjective (toHilb lam hG).surjective e
end GlobalTheory.CoefModel
