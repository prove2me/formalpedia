-- Prove2me | Theorems.hex_0b.hex_57.Thm_GlobalTheory_HenQ_Regroup_fiber_split
-- name    : GlobalTheory.HenQ.Regroup.fiber_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:01.05926+00:00
-- url     : https://prove2.me/theorems/0b579f24-c7bf-5000-8a8a-2a7608492860
-- title:
--   Regroup: fiber split
-- statement:
--   The Regroup construction uses the fiber split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L106-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L106-L138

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

theorem GlobalTheory.HenQ.Regroup.fiber_split (E : Type) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = (2 : ℕ))
    (w w' v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
    (hw' : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w' =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w)
    (hv : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w)
    (hne : w' ≠ w) : v = w ∨ v = w' := by sorry
