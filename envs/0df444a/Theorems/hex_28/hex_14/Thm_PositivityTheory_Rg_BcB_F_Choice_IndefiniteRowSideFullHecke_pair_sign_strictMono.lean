-- Prove2me | Theorems.hex_28.hex_14.Thm_PositivityTheory_Rg_BcB_F_Choice_IndefiniteRowSideFullHecke_pair_sign_strictMono
-- name    : PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.pair_sign_strictMono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:37.869205+00:00
-- url     : https://prove2.me/theorems/2814f1aa-2001-57d6-978c-adb136f6176a
-- title:
--   Indefinite Row Side Full Hecke: pair sign strict Mono
-- statement:
--   The Indefinite Row Side Full Hecke construction uses the pair sign strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L70-L71

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.pair_sign_strictMono {N M : ℕ} {f : Fin N → Fin M} (hf : StrictMono f) (i j : Fin N) : sgn2 (f i) (f j) = sgn2 i j := by sorry
