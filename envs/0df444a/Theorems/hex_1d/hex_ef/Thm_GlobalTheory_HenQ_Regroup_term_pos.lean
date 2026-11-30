-- Prove2me | Theorems.hex_1d.hex_ef.Thm_GlobalTheory_HenQ_Regroup_term_pos
-- name    : GlobalTheory.HenQ.Regroup.term_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:01.057036+00:00
-- url     : https://prove2.me/theorems/1defd378-e579-5c1b-82d2-a9cd2b61a52a
-- title:
--   Regroup: term pos
-- statement:
--   The Regroup construction uses the term pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L38-L45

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

theorem GlobalTheory.HenQ.Regroup.term_pos (E : Type) [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    (1 : ℕ) ≤
      (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal.ramificationIdx'
          v.asIdeal *
        (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal.inertiaDeg'
          v.asIdeal := by sorry
