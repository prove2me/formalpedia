-- Prove2me | Theorems.hex_02.hex_1b.Thm_GlobalTheory_MomOne_ChordLaw_der_eqn
-- name    : GlobalTheory.MomOne.ChordLaw.der_eqn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:21:38.05366+00:00
-- url     : https://prove2.me/theorems/021bf677-fec9-5935-b6b7-a413c9e973c9
-- title:
--   Chord Law: der eqn
-- statement:
--   The Chord Law construction uses the der eqn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L51-L59

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
variable {A B : Type} [CommRing A] [CommRing B]
variable {R : Type} [CommRing R] [Algebra R A]

theorem GlobalTheory.MomOne.ChordLaw.der_eqn {D : Derivation R A A} {W : WeierstrassCurve A} (hD : Const D W) {u w : A}
    (h : eqn W u w = 0) : fu W u w * D w = fw W u w * D u := by sorry
