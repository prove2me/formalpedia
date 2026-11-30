-- Prove2me | Theorems.hex_06.hex_3c.Thm_GlobalTheory_HenQ_Regroup_sum_eq
-- name    : GlobalTheory.HenQ.Regroup.sum_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:43.529141+00:00
-- url     : https://prove2.me/theorems/063cc7e3-005f-5af8-a603-3c13ab9421f3
-- title:
--   Regroup: sum eq
-- statement:
--   The Regroup construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L48-L55

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField

theorem GlobalTheory.HenQ.Regroup.sum_eq (E : Type) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = (2 : ℕ))
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E),
        p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P =
      (2 : ℕ) := by sorry
