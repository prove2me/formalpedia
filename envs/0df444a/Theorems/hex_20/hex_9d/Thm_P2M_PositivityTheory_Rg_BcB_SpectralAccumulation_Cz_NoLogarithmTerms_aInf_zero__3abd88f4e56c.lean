-- Prove2me | Theorems.hex_20.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_zero__3abd88f4e56c
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_zero__3abd88f4e56c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:49:24.335482+00:00
-- url     : https://prove2.me/theorems/209dac17-d61f-5a42-b3aa-195e4aef055e
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf zero  3abd88f4e56c: P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf zero  3abd88f4e56c
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf zero  3abd88f4e56c construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Cz No Logarithm Terms a Inf zero  3abd88f4e56c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogLie.lean#L30-L36

import Definitions.hex_71.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogSt
import Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_6f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.NoLogarithmTerms
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [NumberField E] [IsTotallyComplex E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_zero__3abd88f4e56c (N r : ℕ) : aInf E N r 0 = 1 := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Cz».«NoLogarithmTerms».«aInf_zero'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_NoLogarithmTerms_aInf_zero__3abd88f4e56c
