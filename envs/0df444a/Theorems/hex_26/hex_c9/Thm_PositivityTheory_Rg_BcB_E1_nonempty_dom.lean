-- Prove2me | Theorems.hex_26.hex_c9.Thm_PositivityTheory_Rg_BcB_E1_nonempty_dom
-- name    : PositivityTheory.Rg.BcB.E1.nonempty_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:23:46.896389+00:00
-- url     : https://prove2.me/theorems/26c92a47-28e7-5f19-a1eb-50455e2da4b8
-- title:
--   E1: nonempty dom
-- statement:
--   The E1 construction uses the nonempty dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/KernelDiagonalIntegrableHolds.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/KernelDiagonalIntegrableHolds.lean#L37-L41

import Definitions.hex_48.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelRowsColumnsSquareIntegrable
import Definitions.hex_0f.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_MahlerFinal
import Definitions.hex_ca.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_CutCountOf
import Definitions.hex_fd.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableOf
import Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
import Definitions.hex_ff.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameRight
import Definitions.hex_f2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLogSizeM
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_8a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMulSqLe
import Definitions.hex_ab.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulLeSqAddSq
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
open D1
open MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL

theorem PositivityTheory.Rg.BcB.E1.nonempty_dom (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (a b : ℕ) : Nonempty (PositivityTheory.Rg.BcB.E.Dom E a b) := by sorry
