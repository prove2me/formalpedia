-- Prove2me | Theorems.hex_23.hex_8c.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finGL_unip__7865f9764225
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finGL_unip__7865f9764225
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:01.580509+00:00
-- url     : https://prove2.me/theorems/238cb3a8-b8da-581a-91f2-10a9f8fdc508
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation LV fin GL unip  7865f9764225: P2 M Positivity Theory Rg Bc B Spectral Accumulation LV fin GL unip  7865f9764225
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation LV fin GL unip  7865f9764225 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation LV fin GL unip  7865f9764225 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultOperatorShiftsTwist.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultOperatorShiftsTwist.lean#L109-L116

import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_01.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultOperatorShiftsTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finGL_unip__7865f9764225 {r s : ℕ} (x : BlockIx (r + s) r → Af E) :
    finGL E (r + s) (unip x) = unip fun p => sFin E (x p) := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«LV».«finGL_unip'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finGL_unip__7865f9764225
