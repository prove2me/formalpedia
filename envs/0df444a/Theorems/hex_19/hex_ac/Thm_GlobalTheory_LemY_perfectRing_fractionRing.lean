-- Prove2me | Theorems.hex_19.hex_ac.Thm_GlobalTheory_LemY_perfectRing_fractionRing
-- name    : GlobalTheory.LemY.perfectRing_fractionRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:51.566617+00:00
-- url     : https://prove2.me/theorems/19ac2953-dafc-4707-a54d-03455ec885cf
-- title:
--   Lem Y: perfect Ring fraction Ring
-- statement:
--   The Lem Y construction uses the perfect Ring fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistedDivisibility.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistedDivisibility.lean#L8-L20

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
import Definitions.hex_3e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY

theorem GlobalTheory.LemY.perfectRing_fractionRing (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S]
    [CharP S p] [PerfectRing S p] :
    haveI : CharP (FractionRing S) p :=
      charP_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S)) p
    PerfectRing (FractionRing S) p := by sorry
