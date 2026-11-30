-- Prove2me | Theorems.hex_34.hex_8b.Thm_GlobalTheory_CompanionTheory_SubEigIrr_subEig
-- name    : GlobalTheory.CompanionTheory.SubEigIrr.subEig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:47:12.258177+00:00
-- url     : https://prove2.me/theorems/348baf4f-3f58-572c-b481-833475d6428b
-- title:
--   Sub Eig Irr: sub Eig
-- statement:
--   The Sub Eig Irr construction uses the sub Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubEigenTailHecke.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubEigenTailHecke.lean#L41-L73

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_e7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientOfEigencharacter
import Definitions.hex_67.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep PositivityTheory.Rg.BcB.F.Tail.PExp GlobalTheory.CompanionTheory.SubEig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubEigIrr

theorem GlobalTheory.CompanionTheory.SubEigIrr.subEig : SubEig := by sorry
