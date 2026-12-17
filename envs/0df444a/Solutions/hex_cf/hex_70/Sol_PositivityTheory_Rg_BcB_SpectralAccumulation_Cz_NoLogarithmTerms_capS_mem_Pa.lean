-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms.capS_mem_Pa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:33:02.843929+00:00
-- url     : https://prove2.me/submissions/fc45a1bf-bcde-4945-bfa0-63c7a7b6f91b

import Definitions.hex_6f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogLie
import Definitions.hex_10.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogOde
import Definitions.hex_e9.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogQ
import Definitions.hex_a5.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PSepFacB
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_72.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermTranslateFormulaStatement
import Definitions.hex_40.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterionStatement
import Definitions.hex_79.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficientsStatement
import Definitions.hex_ee.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommuteStatement
import Definitions.hex_b9.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLog
import Theorems.hex_a9.hex_7c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_Sl_mapsTo
import Theorems.hex_25.hex_9f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_capS_mem_Sl
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_capStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
open SepFac
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable (r s : ℕ) (m : (E →+* ℂ) → Multiset ℂ)
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) : capS r s τ u ∈ Pa (Vsp r s m) (Isp r s m) :=
  ⟨fun _ hv => Sl_mapsTo r s m (capS_mem_Sl r s τ u) hv, fun _ hv =>
    ⟨Sl_mapsTo r s m (capS_mem_Sl r s τ u) hv.1, ((CapStable.capStable E r s τ u _).1 hv.2).2⟩⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
