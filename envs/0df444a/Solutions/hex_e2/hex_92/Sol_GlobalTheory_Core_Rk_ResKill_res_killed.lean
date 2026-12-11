-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ResKill.res_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:00:02.027491+00:00
-- url     : https://prove2.me/submissions/7f8ba6ba-b190-4e4c-90ae-2c20b3104eec

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_df.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKillingImpliesVanishingStatement
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKillWittDecompositionStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MajorantExistsAndWittDecompositionStatement
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaMajorantAverageIdentityStatement
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingWittTowerReduction
import Theorems.hex_c2.hex_7d.Thm_GlobalTheory_Core_Rk_ResKill_dblInt_smul_left
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_RegSW_Model_exists_haar_Kmax
import Theorems.hex_16.hex_32.Thm_GlobalTheory_RegSW_Model_exists_isMaj
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f4.hex_f7.Thm_GlobalTheory_T_adelic_iwasawa_decomposition_wittIsotropicStabilizer
import Theorems.hex_1c.hex_2e.Thm_GlobalTheory_T_majorant_exists_and_witt_decomposition
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_T_theta_kill_witt_decomposition
import Theorems.hex_ea.hex_c3.Thm_GlobalTheory_T_theta_killing_implies_vanishing
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_T_theta_majorant_average_identity
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ResKill
namespace GlobalTheory.Core.Rk.ResKill
theorem _root_.solution : GlobalTheory.Published.RegularisedSiegelWeilFirstTerm → ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A : HSp D) (cA : CptF A) (a : GL (Fin A.rank) (AE D)), Defin θ A cA a → (∀ v : FinPl D, (2 : 𝓞 D.host.F) ∈ v.asIdeal → Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v) → ∀ (B W : HSp D) (t : ℕ) (_ : HypDec B W t), HSpace.SigOK B → HSpace.SigOK W → 0 < W.rank → 0 < t → A.rank = W.rank + t → ∀ (χ : (AE D)ˣ →* Circle) (omB : WRep (dblSp A) B) (omW : WRep (dblSp A) W), IsWeilDatumO ψ (dblSp A) B 1 χ omB → IsWeilDatumO ψ (dblSp A) W 1 χ omW → ∀ ν 𝓕, IsCovolOne (ratL B A) ν 𝓕 → ∀ m : Measure (GA D A), m.IsHaarMeasure → ∀ u : GA D A → ℂ, Continuous u → (∀ γ ∈ GQ A, ∀ g, u (γ * g) = u g) → Kills ψ χ omW m u → ∀ φ, IsThetaFunO ψ (dblSp A) B φ → IsKFinVec omB (Khat A a) φ → GlobalTheory.Eis.EisPoleLE A (flat A a (swSec A B omB ν 𝓕 φ) (sZero A B)) (sZero A B) 1 ∧ ∃ E₁, GlobalTheory.Eis.EisCoeffAt A (flat A a (swSec A B omB ν 𝓕 φ) (sZero A B)) (sZero A B) (-1) E₁ ∧ GlobalTheory.Eis.dblInt A χ⁻¹ m E₁ (fun g => conj (u g)) (fun g => conj (u g)) = 0 := by
  intro hPr D ψ θ A cA a hDef h2 B W t d hsB hsW hW ht hA χ omB omW hWB hWW ν 𝓕 hcov m hm u hu hinv hK φ hφ hKφ
  obtain ⟨b, hb⟩ := GlobalTheory.RegSW.Model.exists_isMaj B
  obtain ⟨νK, hνH, hνP⟩ := GlobalTheory.RegSW.Model.exists_haar_Kmax B b
  obtain ⟨μ₁, 𝓕₁, hμ₁⟩ := GlobalTheory.MixModel.exists_isCovolOne D t (dblSp A).rank
  have hrk := d.rank_add
  have hIwA : HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D A a hDef.maj
  have hIwB : HasIw d (Kmax B b) := GlobalTheory.T.adelic_iwasawa_decomposition_wittIsotropicStabilizer D B W t d b h2 hb
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPr D ψ A B W t d (by omega) (by omega) hW χ omB omW hWB hWW a b hDef.maj hb hIwA hIwB
    ν 𝓕 hcov μ₁ 𝓕₁ hμ₁ νK hνH hνP Measure.haar inferInstance
  have hproj : ∀ φ, IsThetaFunO ψ (dblSp A) B φ → IsThetaFunO ψ (dblSp A) B (projK omB νK φ) := fun φ h => (hP1 φ h).1
  have hφ' : IsThetaFunO ψ (dblSp A) W (ikeda ψ d μ₁ 𝓕₁ (projK omB νK φ)) := (hP1 _ (hproj φ hφ)).2
  have hKφ' : IsKFinVec omW (Khat A a) (ikeda ψ d μ₁ 𝓕₁ (projK omB νK φ)) :=
    (GlobalTheory.T.theta_majorant_average_identity D ψ (dblSp A) B W t d 1 χ omB omW hWB hWW b hb νK hνP μ₁ 𝓕₁ hμ₁ hproj).2 (Khat A a) φ hφ hKφ
  refine ⟨hP2 φ hφ hKφ, ?_⟩
  obtain ⟨-, hWitt⟩ := GlobalTheory.T.majorant_exists_and_witt_decomposition D W hsW
  rcases hWitt with hAn | ⟨W₀, r', d₀, hAn₀, hr'⟩
  · obtain ⟨hconv, κ, -, hE⟩ := hP3 hAn
    refine ⟨_, hE φ hφ hKφ, ?_⟩
    rw [dblInt_smul_left, GlobalTheory.T.theta_killing_implies_vanishing D ψ θ A cA a hDef W χ omW hWW m Measure.haar hm inferInstance u hu hinv hK hconv _ hφ'
      hKφ', mul_zero]
  · obtain ⟨b', hb'⟩ := GlobalTheory.RegSW.Model.exists_isMaj W
    have hIw₀ : HasIw d₀ (Kmax W b') := GlobalTheory.T.adelic_iwasawa_decomposition_wittIsotropicStabilizer D W W₀ r' d₀ b' h2 hb'
    obtain ⟨hAux, hReg, κ, -, hE⟩ := hP4 W₀ r' d₀ hAn₀ hr' b' hb' hIw₀ θ hDef.inf
    obtain ⟨τ⟩ : Nonempty D.what₂.Tau := ⟨D.eTau.symm (Classical.arbitrary _)⟩
    obtain ⟨zG, zH, P, hzP⟩ := hReg τ
    obtain ⟨hRI, hE'⟩ := hE τ zG zH P hzP
    refine ⟨_, hE' φ hφ hKφ, ?_⟩
    rw [dblInt_smul_left, GlobalTheory.T.theta_kill_witt_decomposition D ψ θ A cA a hDef W W₀ r' d₀ b' χ omW hWW m Measure.haar hm inferInstance u hu hinv hK
      hAux τ zH P hzP.2.2.2 hRI _ hφ' hKφ', mul_zero]
end GlobalTheory.Core.Rk.ResKill
