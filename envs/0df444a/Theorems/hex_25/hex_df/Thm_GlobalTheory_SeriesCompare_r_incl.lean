-- Prove2me | Theorems.hex_25.hex_df.Thm_GlobalTheory_SeriesCompare_r_incl
-- name    : GlobalTheory.SeriesCompare.r_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:17:48.104847+00:00
-- url     : https://prove2.me/theorems/25df5c77-782c-5d24-bac5-c2510a708740
-- title:
--   Series Compare: r incl
-- statement:
--   The Series Compare construction uses the r incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L201-L205

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}

theorem GlobalTheory.SeriesCompare.r_incl (mt : Match N N' n) {k m L : ℕ} (hL : L = k * m) (hm : m ≠ 0) (p : N.QT k) (p' : N'.QT k) (q : N.QT L)
    (q' : N'.QT L) (a : q.1.1 = p.1.1 ^ m) (b : q.1.2 = p.1.2) (c : q'.1.1 = p'.1.1 ^ m) (d : q'.1.2 = p'.1.2) :
    mt.r k p p' ↔ mt.r L q q' := by sorry
