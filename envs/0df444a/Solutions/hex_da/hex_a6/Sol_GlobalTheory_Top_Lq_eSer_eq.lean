-- Prove2me | solution 1 for GlobalTheory.Top.Lq.eSer_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:03:52.065168+00:00
-- url     : https://prove2.me/submissions/bf78436f-f915-4a59-b0c8-5d703f15794f

import Mathlib
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumCentralIdempotentOfIrrCharacterEqSimpleStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_b5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBlocksOfCuspidalCharacterListStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLabelWeightsOfGreenCuspidalParametrisa
import Theorems.hex_34.hex_01.Thm_GlobalTheory_Top_Lq_ext_back
import Theorems.hex_96.hex_ff.Thm_GlobalTheory_Top_Lq_hasLabel_of
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_Top_Lq_exists_labelO
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_73.hex_60.Thm_Formalism_IndefR_CxPass_Sand_IsPr_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_e0.hex_55.Thm_Formalism_IndefR_NX_Core_IsThOf_unique
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
import Theorems.hex_ea.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Lev_DGamLcm_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_d4.hex_8c.Thm_Formalism_L2_NG_IsLabelOf_unique
import Theorems.hex_8b.hex_a7.Thm_Formalism_L2_Th1_F_EndoZ_T_unique
import Theorems.hex_2a.hex_ec.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_unique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_GoodCharsCompare_Tr_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_82.hex_76.Thm_GlobalTheory_T_finsum_centralIdempotentOfIrrCharacter_eq_simple
import Theorems.hex_dd.hex_61.Thm_GlobalTheory_T_harishChandraSeriesLabel_exists_unique_GLn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Top GlobalTheory.Top.Lq
open CategoryTheory Polynomial GlobalTheory.GLq Formalism.IrreducibleCountingLemmas.TYPES UniqueFactorizationMonoid GlobalTheory.SerCmp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable (L : LabelDatum g) {C : LabelConv (ZMod g)} (O : LabelMap (ZMod g) C) {σ π : (ZMod g)[X] → (ZMod g)[X]}
  (hσ : ∀ d P, IsPrimeLab d P → IsPrimeLab d (σ P) ∧ π (σ P) = P)
  (h1 : ∀ (d : ℕ) (V : FDRep ℂ (GL (Fin d) (ZMod g))), 1 ≤ d → Simple V → IsCuspidal (ZMod g) V →
        IsCuspOf L (σ (O.lab d V)) (fun x => V.character x))
include h1
include hσ
namespace GlobalTheory.Top.Lq
theorem _root_.solution (h5 : 5 ≤ g) (hG : Green) (r : ℕ) {f : (ZMod g)[X]} (hm : f.Monic) (h0 : f.coeff 0 ≠ 0) :
    Formalism.L2.NT.eSerO O r f = eSerC L r (ext σ f) := by
  have hB : ∀ τ : FDRep ℂ (GL (Fin r) (ZMod g)), Simple τ →
      (HasLabel L (fun x => τ.character x) (ext σ f) ↔ HasLabelO O τ f) := fun τ hτ => by
    refine ⟨fun h => ?_, hasLabel_of L O h1 τ f hτ⟩
    obtain ⟨f', a, b, c⟩ := exists_labelO L O τ _ hτ h
    have e := ((GlobalTheory.T.harishChandraSeriesLabel_exists_unique_GLn g L h5 hG r).1 _ ⟨τ, hτ, fun _ => rfl⟩).unique h (hasLabel_of L O h1 τ f' hτ c)
    have e' : f = f' := by rw [← ext_back hσ hm h0, e, ext_back hσ a b]
    exact e' ▸ c
  unfold eSerC Formalism.L2.NT.eSerO
  rw [GlobalTheory.T.finsum_centralIdempotentOfIrrCharacter_eq_simple]
  refine finsum_congr fun z => finsum_congr_Prop (propext ?_) fun _ => rfl
  constructor
  · rintro ⟨τ, hτ, hz, hl⟩
    exact ⟨τ, hτ, hz, (hB τ hτ).2 hl⟩
  · rintro ⟨τ, hτ, hz, hl⟩
    exact ⟨τ, hτ, hz, (hB τ hτ).1 hl⟩
end GlobalTheory.Top.Lq
