-- Prove2me | solution 1 for GlobalTheory.BotLValue.charL_holValueAt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:13.27281+00:00
-- url     : https://prove2.me/submissions/b36c1af2-c521-499c-a820-1759ac4a320a

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_10.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitive
import Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
import Definitions.hex_05.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityType
import Definitions.hex_1c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponent
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_BotLValue_exists_heckeL_ne_zero
import Theorems.hex_34.hex_a3.Thm_GlobalTheory_BotLValue_isCMType_embOver
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_10.hex_f1.Thm_GlobalTheory_Cont_holValueAt_self
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_15.hex_15.Thm_GlobalTheory_DefU_NonTriv_exists_hchar
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_82.hex_e9.Thm_GlobalTheory_HeckeBridge_exists_hchar
import Theorems.hex_8a.hex_aa.Thm_GlobalTheory_HeckeUnitaryInf_isUnitary_of_hasInf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_LFun_heckeFam_of_not_unrAt
import Theorems.hex_02.hex_26.Thm_GlobalTheory_LFun_heckeFam_of_unrAt
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_40.hex_db.Thm_GlobalTheory_Mem_AntiChar_exists_hchar
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ca.hex_63.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_abs
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_42.hex_39.Thm_GlobalTheory_SqStep_heckeL_eq_of_ram
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BotLValue
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
namespace GlobalTheory.BotLValue
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (χ : Chr F E), IsHecke F E χ → ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ 0 →
    ∀ (k : InfinitePlace F → ℤ) (d : ℕ), HasExp B.emb χ k → (∀ w, (d : ℤ) < |k w|) → ∀ T : Finset (Pl F), UnrOff χ (T : Set (Pl F)) →
    (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → ¬ UnrAt χ w) → ∀ z : ℤ, -(d : ℤ) ≤ 2 * z →
      ∃ c : ℂ, c ≠ 0 ∧ GlobalTheory.Cont.HolValueAt (charL χ (T : Set (Pl F))) (z : ℂ) c := by
  intro hK F E _ _ _ _ _ σ B hB χ hχ _ k d hk hd T _ hram z hz
  have := hB.cm.2.1
  obtain ⟨H, hloc, hinf⟩ := GlobalTheory.HeckeBridge.exists_hchar F E σ hB.cm χ hχ
  have hi := hinf _ _ hk
  have hu := GlobalTheory.HeckeUnitaryInf.isUnitary_of_hasInf E H _ _ hi
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨L, hL, hne⟩ := exists_heckeL_ne_zero hK.heckeTateFunctionalEquation.abs (isCMType_embOver hB.cm B.emb) hu hi
    ⟨w₀, fun h => by have := hd w₀; rw [h, abs_zero] at this; omega⟩
  have hun : ∀ w, UnrAt χ w ↔ H.UnrAt w := fun w => forall₂_congr fun x _ => by rw [hloc]
  have hfam : charFam χ = heckeFam H := funext fun w => by
    by_cases h : H.UnrAt w
    · rw [heckeFam_of_unrAt h, charFam_of_unrAt ((hun w).2 h)]
      exact congrArg _ (hloc _ _).symm
    · rw [heckeFam_of_not_unrAt h]
      exact if_neg (mt (hun w).1 h)
  refine ⟨L z, hne z fun w => by have := hd w; omega, ?_⟩
  refine (GlobalTheory.Cont.holValueAt_self (σ := (z : ℂ).re - 1) (fun s _ => hL.1.analyticAt s) (by linarith)).congr
    ⟨1, fun s hs => ?_⟩
  rw [charL, hfam]
  exact (GlobalTheory.SqStep.heckeL_eq_of_ram (S := above E (T : Set (Pl F))) (fun w hw => mt (hun w).2 (hram w hw)) hL hs).symm
end GlobalTheory.BotLValue
