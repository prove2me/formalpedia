-- Prove2me | Theorems.hex_16.hex_c8.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockCapelli_zspan_fd
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.zspan_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:05:13.780973+00:00
-- url     : https://prove2.me/theorems/16c8585b-389d-5541-afa4-4e16bc26ad85
-- title:
--   Block Capelli: zspan fd
-- statement:
--   The Block Capelli construction uses the zspan fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapC.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksCapC.lean#L32-L36

import Definitions.hex_61.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksCapB
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpand
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_d3.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksCapC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.CompanionTheory.CTFin GlobalTheory.BlockCap PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockCapelli.zspan_fd {a : ℕ} {k : ℕ} (b : Fin k → Sm E a) (hb : ∀ i, IsAutForm (b i)) : FiniteDimensional ℂ (zspan b) := by sorry
