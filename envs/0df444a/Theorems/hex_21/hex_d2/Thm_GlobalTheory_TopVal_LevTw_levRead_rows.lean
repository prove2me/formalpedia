-- Prove2me | Theorems.hex_21.hex_d2.Thm_GlobalTheory_TopVal_LevTw_levRead_rows
-- name    : GlobalTheory.TopVal.LevTw.levRead_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:04:00.857169+00:00
-- url     : https://prove2.me/theorems/21d2fdca-2530-5c0e-bc3b-2676e8a0a6ed
-- title:
--   Lev Tw: lev Read rows
-- statement:
--   The Lev Tw construction uses the lev Read rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L240-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L240-L245

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_1f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevIsReadsTw
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterEqOneOfDeepAtSplitBadPlace
import Definitions.hex_e9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTrivialNearOneOfLocalBadPlaces
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyNhdsOneAdelicMatrixCongruentOneAtPrime
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_0a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBadPrimeOverBadPlaceOfChain
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_87.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClass
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.LevTw
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.TopVal.LevTw.levRead_rows (K : Ctx) (B : GlobalTheory.Mem.Base) (f : Top.Fr B.toPre) (T : TwDat B) (w : Bl.ColW B f T) (Z : w.Lt)
    (Wt : Set B.places.Pl) (p0 : BaseLevelRowSide (w.D Z)) (t : Bl.RowsT K w Z Wt p0) :
    LevRead w.I w.l Z t.r.z.R.toLevCh (t.r.z.R.toRealDat.levR t.r.z.F.lv2 true) t.r.Y.tup := by sorry
