-- Prove2me | Theorems.hex_2f.hex_07.Thm_GlobalTheory_SeriesCompare_qEq_qMap
-- name    : GlobalTheory.SeriesCompare.qEq_qMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:17:48.055319+00:00
-- url     : https://prove2.me/theorems/2f07f2cd-19dd-5345-9332-f31e7759910c
-- title:
--   Series Compare: q Eq q Map
-- statement:
--   The Series Compare construction uses the q Eq q Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SummableEvTOfQMap.lean#L273-L276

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
variable {O : Type} [CommRing O] {N N' : NumD O} (I : NumD.Hom (RingHom.id O) N N')

theorem GlobalTheory.SeriesCompare.qEq_qMap {k : ℕ} (hi : Function.Injective (qMap I k)) {p q : N.QT k} :
    N'.QEq (qMap I k p) (qMap I k q) ↔ N.QEq p q := by sorry
