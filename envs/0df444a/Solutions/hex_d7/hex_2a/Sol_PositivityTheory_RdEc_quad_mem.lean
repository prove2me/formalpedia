-- Prove2me | solution 1 for PositivityTheory.RdEc.quad_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:58:53.694886+00:00
-- url     : https://prove2.me/submissions/74e8993c-797d-4276-8b22-8e172e22f374

import Mathlib
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_c2.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_EcHeisSch
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_InertIwasawa_exists_std
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_87.hex_16.Thm_GlobalTheory_RawLift_exists_hecke_resEta
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_16.hex_49.Thm_GlobalTheory_StdUnn_Inhab_weil_exists
import Theorems.hex_0d.hex_84.Thm_GlobalTheory_StdUnn_Model_exists_unip
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_ThetaAllChar_exists_std
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.RdEc
variable {D : D7}
namespace PositivityTheory.RdEc
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D)
    {n : ℕ} (b : Mx D n n) (hb : adj b = b) {φ : Mx D V.rank n → ℂ} (hφ : φ ∈ schwartzA θ V.rank n) :
    (fun z => ψ (halfTr (Matrix.trace (b * GlobalTheory.StdUnn.inner V z z))) * φ z) ∈ schwartzA θ V.rank n := by
  obtain ⟨ψ₀, h₀, lam, hlam, hψeq⟩ := GlobalTheory.ThetaAllChar.exists_std hψ
  have hsh : ψ = shift ψ₀ lam := by
    ext x
    rw [hψeq]
    rfl
  obtain ⟨μ, 𝓕, hμ⟩ := exists_isCovolOne D V.rank n
  obtain ⟨χ, h1, h2⟩ := GlobalTheory.RawLift.exists_hecke_resEta D V.rank
  obtain ⟨ω, hω⟩ := GlobalTheory.StdUnn.Inhab.weil_exists D n V ψ₀ h₀ lam hlam χ h1 h2 θ hθ μ 𝓕 hμ
  rw [← hsh] at hω
  obtain ⟨g, hg⟩ := (GlobalTheory.StdUnn.Model.exists_unip b).2 hb
  have := (ω g ⟨φ, hφ⟩).2
  rwa [show (ω g ⟨φ, hφ⟩).1 = _ from funext (hω.unip g b hg ⟨φ, hφ⟩)] at this
end PositivityTheory.RdEc
