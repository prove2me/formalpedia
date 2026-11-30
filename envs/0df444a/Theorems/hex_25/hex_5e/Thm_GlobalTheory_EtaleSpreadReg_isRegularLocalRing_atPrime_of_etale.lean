-- Prove2me | Theorems.hex_25.hex_5e.Thm_GlobalTheory_EtaleSpreadReg_isRegularLocalRing_atPrime_of_etale
-- name    : GlobalTheory.EtaleSpreadReg.isRegularLocalRing_atPrime_of_etale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:18.74113+00:00
-- url     : https://prove2.me/theorems/255efbf4-101f-447f-85d6-f2ecf8d9bed6
-- title:
--   Etale Spread Reg: is Regular Local Ring at Prime of etale
-- statement:
--   The Etale Spread Reg construction uses the is Regular Local Ring at Prime of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L44-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L44-L70

import Mathlib
import Definitions.hex_6f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualHopfOrderGaussSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.EtaleSpreadReg

theorem GlobalTheory.EtaleSpreadReg.isRegularLocalRing_atPrime_of_etale (S T : Type*) [CommRing S] [IsNoetherianRing S]
    [CommRing T] [Algebra S T] [Algebra.Etale S T] (q : Ideal T) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (q.under S))) :
    IsRegularLocalRing (Localization.AtPrime q) := by sorry
