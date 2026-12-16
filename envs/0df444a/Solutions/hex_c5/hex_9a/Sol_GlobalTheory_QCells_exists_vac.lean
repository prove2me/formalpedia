-- Prove2me | solution 1 for GlobalTheory.QCells.exists_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:25.557757+00:00
-- url     : https://prove2.me/submissions/421d7e43-1906-462d-b737-ce85e6b6edd7

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepFinitelyManyCellsUniformProoStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySupportedSplitPlacesEqProdLocalParts
import Definitions.hex_ef.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitone
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeStabilizerTwistAndLevelAway
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_a5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaStepIntegrandFiniteDoubleCosets
import Theorems.hex_63.hex_5a.Thm_GlobalTheory_QCells_comb_aconv_strip
import Theorems.hex_91.hex_d5.Thm_GlobalTheory_QCells_model_comb
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_QCells_sum_eq_eFin
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_11.hex_04.Thm_GlobalTheory_EtaProduct_cA_algebraMap
import Theorems.hex_76.hex_3c.Thm_GlobalTheory_FinPl_FrameLat_sum_mem_idAt
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_FinWeilO_cA_algebraMap
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_50.hex_ec.Thm_GlobalTheory_LocWeil_PlaceIdem_eFin_mul_eFin
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_58.hex_16.Thm_GlobalTheory_SplitCut_cA_algebraMap
import Theorems.hex_85.hex_bf.Thm_GlobalTheory_SplitCut_eFin_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QCells
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {S : Dbl2 ψ σ}
open GlobalTheory.SplitCut GlobalTheory.LocWeil.PlaceIdem
namespace GlobalTheory.QCells
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {r : ℕ} (Q : Fin r → QStep S) (hinj : Function.Injective fun i => (Q i).q.v)
    (f₁ : WO S.B.V S.J.W → ℂ) (f₂ : WO S.J.W S.B'.V → ℂ) (hv : ∀ i, (Q i).Vac f₁ f₂) (i : Fin r) :
    ∃ f₁' f₂', (Q i).Vac f₁' f₂' ∧ comb ψ _ _ (aconv (List.ofFn fun i => (Q i).D₁)) f₁ = comb ψ _ _ (Q i).D₁ f₁' ∧
      comb ψ _ _ (aconv (List.ofFn fun i => (Q i).D₂)) f₂ = comb ψ _ _ (Q i).D₂ f₂' := by
  let E : Fin r → AE D := fun i => (Q i).q.e + cA D (Q i).q.e
  have hE : ∀ i, E i = algebraMap (AF D.host.F) (AE D) (eFin D.host.F (Q i).q.v) := fun i => sum_eq_eFin (Q i).q
  have hc : ∀ i, cA D (E i) = E i := fun i => by rw [hE]; exact cA_algebraMap _
  have he : ∀ i, E i * E i = E i := fun i => by rw [hE, ← map_mul, eFin_idem]
  have ho : ∀ i j, i ≠ j → E i * E j = 0 := fun i j hij => by
    rw [hE, hE, ← map_mul, eFin_mul_eFin _ (fun h => hij (hinj h)), map_zero]
  have hi : ∀ i, infPart D (E i) = 0 := fun i =>
    (RingHom.mem_ker).1 (Ideal.mem_inf.1 (GlobalTheory.FinPl.FrameLat.sum_mem_idAt (p := (Q i).q))).1
  obtain ⟨c₁, h₁, e₁⟩ := comb_aconv_strip ψ _ _ E (fun i => (Q i).D₁) hc he ho hi (fun i => (Q i).dat₁.1) i
  obtain ⟨c₂, h₂, e₂⟩ := comb_aconv_strip ψ _ _ E (fun i => (Q i).D₂) hc he ho hi (fun i => (Q i).dat₂.1) i
  exact ⟨comb ψ _ _ c₁ f₁, comb ψ _ _ c₂ f₂, ⟨model_comb ψ _ _ hψ (ofSplit (Q i).q) _ _ (hc i) (he i) c₁ h₁ f₁ (hv i).1,
    model_comb ψ _ _ hψ (ofSplit (Q i).q) _ _ (hc i) (he i) c₂ h₂ f₂ (hv i).2⟩, e₁ f₁, e₂ f₂⟩
end GlobalTheory.QCells
