-- Prove2me | Theorems.hex_21.hex_25.Thm_PositivityTheory_Rg_BcB_F_Choice_IndefiniteRowSideFullHecke_not_hi_lt_lo
-- name    : PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.not_hi_lt_lo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:17:17.761323+00:00
-- url     : https://prove2.me/theorems/2125222d-0de6-599b-bab5-a7c6c7d31864
-- title:
--   Indefinite Row Side Full Hecke: not hi lt lo
-- statement:
--   The Indefinite Row Side Full Hecke construction uses the not hi lt lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L177-L179

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke

theorem PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.not_hi_lt_lo {n : ℕ} (i j : Fin (n / 2)) : ¬ hi n i < lo n j := by sorry
