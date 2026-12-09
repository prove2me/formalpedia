-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.whit_eq_coefN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:39:13.7006+00:00
-- url     : https://prove2.me/submissions/1d31969f-653c-4378-bbce-126a09767e89

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_CompanionTheory_SiegelND_integral_map_of
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_CompanionTheory_SiegelND_tupOf_tupInv
import Theorems.hex_ea.hex_2f.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_tupOf
import Theorems.hex_a0.hex_b3.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_add
import Theorems.hex_05.hex_37.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupInv
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupOf
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_CompanionTheory_SiegelND_borel_tup
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_CompanionTheory_SiegelND_hR_tup
import Theorems.hex_57.hex_9b.Thm_GlobalTheory_CompanionTheory_SiegelND_sdW_map
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_CompanionTheory_SiegelND_hermFrom_hermTo
import Theorems.hex_24.hex_39.Thm_GlobalTheory_CompanionTheory_SiegelND_hermTo_hermFrom
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_CompanionTheory_SiegelND_hermTo_add
import Theorems.hex_f7.hex_67.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_hermTo
import Theorems.hex_d1.hex_0b.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_hermFrom
import Theorems.hex_a7.hex_45.Thm_GlobalTheory_CompanionTheory_SiegelND_sdHerm_map
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CompanionTheory.SiegelND
theorem _root_.solution : ∀ (D : D7) (r : ℕ) (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ →
  ∀ μ : Measure (Mx D V.rank r), (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕) →
  ∀ lam : Measure (hermA D r), (∃ 𝓖, IsCovolOneH lam 𝓖) →
  ∃ (dx : Measure (Fin r → Fin V.rank → AE D)) (db : Measure (HermR (AF D.host.F) D.sp.cm.sig r)),
    SdW D.host.F D.host.E D.sp.cm.sig V.rank V.gram (AF D.host.F) ψ r dx ∧
    SdHerm D.host.F D.host.E D.sp.cm.sig (AF D.host.F) ψ r db ∧
    ∀ (φ : Mx D V.rank r → ℂ) (β : HermE D r),
      W ψ V μ lam φ β = coefN D.sp.cm.sig V.gram ψ dx db (fun X => φ (tupOf X)) β.1 := by
  rintro D r V ψ hψ μ ⟨𝓕, hμ⟩ lam ⟨𝓖, hl⟩
  refine ⟨μ.map tupInv, lam.map hermTo, sdW_map V hψ hμ, sdHerm_map hψ hl,
    fun φ β => ?_⟩
  obtain ⟨i1, -, i3, -, -, -⟩ := lattice_Mx D r r
  obtain ⟨k1, -, -, -, -, -⟩ := lattice_Mx D V.rank r
  haveI : IsTopologicalAddGroup (Mx D r r) := i1
  haveI : IsTopologicalAddGroup (Mx D V.rank r) := k1
  haveI : SecondCountableTopology (Mx D r r) := i3
  haveI : BorelSpace (Mx D r r) := ⟨rfl⟩
  haveI : BorelSpace (Mx D V.rank r) := ⟨rfl⟩
  haveI : SecondCountableTopology (hermA D r) := Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : BorelSpace (hermA D r) := Subtype.borelSpace _
  haveI : IsTopologicalAddGroup (Matrix (Fin r) (Fin r) (AE D)) := i1
  haveI : BorelSpace (HermR (AF D.host.F) D.sp.cm.sig r) := ⟨rfl⟩
  haveI : BorelSpace (Fin r → Fin V.rank → AE D) := borel_tup
  obtain ⟨j1, -⟩ := Formalism.IndefR.Eqv.ae_facts D
  unfold W coefN
  rw [integral_map_of (hermTo (D := D) (r := r)) hermFrom hermFrom_hermTo hermTo_hermFrom hermTo_add continuous_hermTo continuous_hermFrom]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have hstar : starN D.sp.cm.sig V.gram ψ (μ.map tupInv) (fun X => φ (tupOf X)) (hermTo b) = Jt ψ V μ φ b := by
    unfold starN Jt
    rw [integral_map_of tupInv tupOf tupOf_tupInv tupInv_tupOf tupInv_add continuous_tupInv continuous_tupOf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hg : gramR (AF D.host.F) D.sp.cm.sig V.gram (tupInv y) =
        GlobalTheory.StdUnn.inner V y y := by
      ext a c
      exact hR_tup V y y a c
    change φ y * ψ (_ * Algebra.trace _ _ (Matrix.trace (b.1 * gramR (AF D.host.F) D.sp.cm.sig V.gram (tupInv y)))) = _
    rw [hg]
    rfl
  change _ = starN D.sp.cm.sig V.gram ψ _ _ (hermTo b) * _
  rw [hstar]
  rfl
end GlobalTheory.CompanionTheory.SiegelND
