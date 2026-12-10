-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.jPos_of_idemEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:48:06.653804+00:00
-- url     : https://prove2.me/submissions/90e9640e-5136-4bb3-a655-cf411e1aa016

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_e1.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatementStatement
import Definitions.hex_fa.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatementStatement
import Definitions.hex_0b.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatementStatement
import Definitions.hex_17.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactnessStatementStatement
import Definitions.hex_d3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatementStatement
import Definitions.hex_1a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponentsStatement
import Definitions.hex_c5.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_JacquetPiatetskiBoundHolds
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceRankCutOfAlternativeStatement
import Definitions.hex_18.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompactBis
import Definitions.hex_4c.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_JPosOfIdemEx
import Theorems.hex_22.hex_b8.Thm_GlobalTheory_T_alternative_local_computation_of_components
import Theorems.hex_01.hex_17.Thm_GlobalTheory_T_compactness_statement
import Theorems.hex_ce.hex_2e.Thm_GlobalTheory_T_height_bound_statement
import Theorems.hex_12.hex_50.Thm_GlobalTheory_T_iwasawa_decomposition_statement
import Theorems.hex_55.hex_e1.Thm_GlobalTheory_T_jacquet_piatetski_bound_holds
import Theorems.hex_c0.hex_f1.Thm_GlobalTheory_T_positivity_statement
import Theorems.hex_fb.hex_fd.Thm_GlobalTheory_T_section_eigenfunction_maximal_compact
import Theorems.hex_8b.hex_b6.Thm_GlobalTheory_T_split_place_rank_cut_of_alternative
import Theorems.hex_bb.hex_ba.Thm_GlobalTheory_T_uniform_boundedness_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
namespace GlobalTheory.CompanionTheory.Jp
theorem _root_.solution : IdemEx → JPos := by
  intro _ D n r t hrt hr ψ hψ χ hχ hres nb hnb S
  have hB2 : SplitPlaceRankCutEigenvalue := GlobalTheory.T.split_place_rank_cut_of_alternative (GlobalTheory.T.alternative_local_computation_of_components GlobalTheory.T.iwasawa_decomposition_statement GlobalTheory.T.height_bound_statement GlobalTheory.T.uniform_boundedness_statement GlobalTheory.T.compactness_statement GlobalTheory.T.positivity_statement)
  obtain ⟨v, hvS, hpsi, τ, hchi⟩ := GlobalTheory.T.jacquet_piatetski_bound_holds D r ψ hψ χ hχ hres S
  obtain ⟨C, c, hK, hd, hc, hint⟩ := hB2 D n r t hrt hr ψ hψ nb hnb v hpsi τ
  refine ⟨v, hvS, C, c, hK, hd, hc, ?_⟩
  intro νv hH hP z f _ hlaw hinv g
  exact GlobalTheory.T.section_eigenfunction_maximal_compact D n χ nb hnb v τ hchi C νv hH z (c z) (hint νv hH hP z) f hlaw hinv g
end GlobalTheory.CompanionTheory.Jp
