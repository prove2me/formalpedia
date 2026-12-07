-- Prove2me | Theorems.hex_27.hex_a5.Thm_GlobalTheory_LoopVol_volRC_le
-- name    : GlobalTheory.LoopVol.volRC_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:19:19.952081+00:00
-- url     : https://prove2.me/theorems/27a5e647-1ec8-57c0-b5f4-df68a0b50df1
-- title:
--   Loop Vol: vol RC le
-- statement:
--   The Loop Vol construction uses the vol RC le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserCovolumeRelevantTermLeHeightPow.lean#L24-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserCovolumeRelevantTermLeHeightPow.lean#L24-L103

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTermStatement
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeLeRootCoordinateCoverStatement
import Definitions.hex_eb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorGramMatrixConstDoubleCosetStatement
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeRelevantTermLeHeightPow
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LoopVol
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LoopVol.volRC_le : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C : ℝ, ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (hI : SIso D.s (sOf hF)) (W : WittDat X) (H : TieHyp W hI) (Am : AmpDat X) (hV : PvalForm W hI Am) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Formalism.MainNotions.S.Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t → Formalism.L2.SG.LoopTerm.volRC hI t ≤ Formalism.MainNotions.S.Cnt.HHZ D large₂.sc.b C (ZhatL ((termTieOf W hI H Am hV).fl t) ((termTieOf W hI H Am hV).fl' t)) ^ (C * (D.R.rS : ℝ) ^ 2) := by sorry
