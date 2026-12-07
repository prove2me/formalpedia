-- Prove2me | solution 2 for GlobalTheory.FlipRun.exists_arrowModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:09.870915+00:00
-- url     : https://prove2.me/submissions/40debc0d-744e-4b32-934c-0c3df3be1bf3

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathConvZipFock
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhat
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Theorems.hex_17.hex_e1.Thm_GlobalTheory_FlipRun_arrow_data
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_21.hex_b6.Thm_GlobalTheory_FunObj_LocTensor_exists_model
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_LowestKTypeDetermines_exists_model
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_aa.hex_77.Thm_GlobalTheory_PlaceModelInj_placeModel_ne_zero
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_exists_model
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_c3.hex_28.Thm_GlobalTheory_SchrTheta_isTheta_placeModel
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_isSBHalf_halfInd
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.FlipRun
theorem _root_.solution {W : G.Weil} (ρ : RealMatch W) {μ₀ : T} (hL : L.Is μ₀) {t : T} {e : AE D}
    (he : IsIdemSum e (locPl G t)) {a : Arrow T} (ha : IsGridArrow D.R.m t a) :
    ∃ Tm : Sch G a →ₗ[ℂ] Sch G a,
      (∀ φ f, IsLocVec W a.pair e (vacOf ρ a) φ f ↔ IsSBHalf e (latA G a) φ ∧ f = Tm φ) ∧
      (∀ φ, IsSBHalf e (latA G a) φ → Tm φ = 0 → φ = 0) ∧
      ∀ φ, IsSBHalf e (latA G a) φ → IsThetaFunO W.ψ _ _ (Tm φ) := by
  obtain ⟨hS, hT, hv⟩ := arrow_data ρ hL ha
  obtain ⟨T₀, h0, h1⟩ := LocTensor.exists_model hS hT he hv
  obtain ⟨⟨Tm, hTm⟩, h2⟩ := h1 _ (GlobalTheory.isSBHalf_halfInd e _)
  have hm := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hi := GlobalTheory.PlaceVec.idemSum_infPart he
  have hf : vacOf ρ a ≠ 0 := by
    have h3 := hTm.vac
    rw [one_smul, ← h2 Tm hTm] at h3
    exact h3 ▸ h0
  refine ⟨Tm, fun φ f => ⟨fun h => ⟨h.1, h.2.2 Tm hTm⟩, fun h => ⟨h.1, ?_⟩⟩, fun φ hφ h => ?_, fun φ hφ => ?_⟩
  · rw [h.2, ← (h1 φ h.1).2 Tm hTm]
    exact h1 φ h.1
  · by_contra h'
    exact GlobalTheory.PlaceModelInj.placeModel_ne_zero D W.ψ _ _ _ _ e _ φ Tm W.ψ_std hS hT hm he.2 hi hTm hf hφ h' h
  · exact GlobalTheory.SchrTheta.isTheta_placeModel D W.ψ W.ψ_std _ _ _ _ hS hT e hm hi _ hv.2.theta Tm hTm φ hφ
end GlobalTheory.FlipRun
