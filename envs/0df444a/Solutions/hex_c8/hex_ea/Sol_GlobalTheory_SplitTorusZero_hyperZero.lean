-- Prove2me | solution 1 for GlobalTheory.SplitTorusZero.hyperZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:01:02.75719+00:00
-- url     : https://prove2.me/submissions/0e88f11a-ab11-48d0-ae36-04548e0816c1

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_1d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjMemStandardLeviOfReducibleCharpolyStatement
import Definitions.hex_b8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestDataTraceIdentityStatement
import Definitions.hex_da.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEqZeroOfCommuteSepAlg
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Theorems.hex_05.hex_02.Thm_GlobalTheory_SplitTorusZero_exists_minLevi
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_SplitTorusZero_rat_mem_GQ
import Theorems.hex_fe.hex_d6.Thm_GlobalTheory_SplitTorusZero_zeroClause_of_conj
import Theorems.hex_97.hex_9c.Thm_GlobalTheory_SplitTorusZero_summable_class
import Theorems.hex_82.hex_a5.Thm_GlobalTheory_SplitTorusZero_fd_of_quot
import Theorems.hex_34.hex_92.Thm_GlobalTheory_SplitTorusZero_exists_regular
import Theorems.hex_12.hex_68.Thm_GlobalTheory_SplitTorusZero_exists_haar_cent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_da.hex_de.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_classKernel_mul
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_d3.hex_97.Thm_GlobalTheory_Orb_IsTestFnG_isPureTensor
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_Orb_IsTestFn_isPureTensor
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_6d.hex_ed.Thm_GlobalTheory_T_elliptic_trace_from_model
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_T_exists_conj_mem_standardLevi_of_reducible_charpoly
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_T_test_data_trace_identity
import Theorems.hex_8c.hex_35.Thm_GlobalTheory_TruncKer_exists_isGood
import Theorems.hex_27.hex_8e.Thm_GlobalTheory_regSS_conjClass_isSSClass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitTorusZero
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
variable {D : D7} {V : HSp D}
namespace GlobalTheory.SplitTorusZero
theorem _root_.solution : GlobalTheory.Published.LabesseWaldspurger → GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing.ParabolicAndConstTerm →
    GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish → GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple → HyperZero := by
  intro hLW hPC hTV hRS D V lam S M T U μa μf μ _ _ fa ff hTD γ hreg hirr hna
  obtain ⟨Φ, L, a, hgood⟩ := exists_isGood V
  obtain ⟨g, P, hP⟩ := exists_minLevi Φ γ
  refine zeroClause_of_conj μ _ γ g ?_
  set γ0 := g * γ * g⁻¹ with hγ0
  have hreg0 : IsRegSS γ0.1.1 := by
    show IsRegSS ((g.1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) * γ.1.1 * ((g.1)⁻¹ : GL (Fin V.rank) D.host.E).1)
    unfold IsRegSS
    rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact hreg
  have hPne : P ≠ ∅ := by
    obtain ⟨g', P', hpar', hne', hmem'⟩ := GlobalTheory.T.exists_conj_mem_standardLevi_of_reducible_charpoly hTD.1.pos hRS Φ γ hreg hirr hna
    have e : g' * g⁻¹ * γ0 * (g' * g⁻¹)⁻¹ = g' * γ * g'⁻¹ := by rw [hγ0]; group
    have hle := hP.2.2 (g' * g⁻¹) P' hpar' (e ▸ hmem')
    rintro rfl
    have := Finset.card_pos.2 hne'
    rw [Finset.card_empty] at hle
    omega
  have hf : tensor D.sp.cm.sig V.gram fa ff ∈ CcGA V :=
    (IsTestFnG.isPureTensor ⟨fa, ff, hTD.2.2.2.2.2.1, hTD.2.2.2.2.2.2, rfl⟩).2
  obtain ⟨c1, hc1⟩ := ((hLW.2 D V Φ L a hgood).2 μ).1 _ hf
  obtain ⟨dt, hdt⟩ := exists_haar_cent (rat V γ0)
  obtain ⟨c2, hc2⟩ := ((hLW.2 D V Φ L a hgood).2 μ).2 _ hf γ0 hreg0 P hP dt
  obtain ⟨Tr, h1, h2⟩ := exists_regular (k := wittIndex V) c1 c2
  have hint := (hc1 Tr h1).1 _ (GlobalTheory.regSS_conjClass_isSSClass γ0 hreg0)
  have heq := (hc2 Tr h2).2
  have hz := GlobalTheory.T.elliptic_trace_from_model hLW hPC hTV hRS D V lam S M T U μa μf μ fa ff hTD Φ L a hgood γ0 hreg0 P hP hPne dt Tr
  have hk : kT Φ (levelAll D.sp.cm.sig V.gram L a) {δ | IsConj γ0 δ} (tensor D.sp.cm.sig V.gram fa ff) Tr =
      classKernel (GQ V) (rat V γ0) (tensor D.sp.cm.sig V.gram fa ff) :=
    funext (GlobalTheory.T.test_data_trace_identity hPC hTD Φ _ γ0 Tr)
  rw [hk] at hint heq
  intro 𝓕 h𝓕
  have hinv : GlobalTheory.AutomorphicL2Unitary.LeftInv (GQ V) (classKernel (GQ V) (rat V γ0) (tensor D.sp.cm.sig V.gram fa ff)) :=
    fun δ hδ x => classKernel_mul _ _ hδ x
  obtain ⟨hi, hv⟩ := fd_of_quot h𝓕 hinv hint
  refine ⟨summable_class (GlobalTheory.Orb.continuous_of_mem_ccAd hf).2 (rat_mem_GQ γ0), hi, ?_⟩
  rw [hv, heq, hz, mul_zero]
end GlobalTheory.SplitTorusZero
