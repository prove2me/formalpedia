-- Prove2me | Theorems.hex_48.hex_94.Thm_GlobalTheory_LKMid_unramifiedPadicFrobeniusAlgEquiv_pow_apply_eq_iterate
-- name    : GlobalTheory.LKMid.unramifiedPadicFrobeniusAlgEquiv_pow_apply_eq_iterate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:15.286397+00:00
-- url     : https://prove2.me/theorems/489459d0-2c5c-5789-b1c5-7f47b2d5bca9
-- title:
--   LKMid: unramified Padic Frobenius Alg Equiv pow apply eq iterate
-- statement:
--   The LKMid construction uses the unramified Padic Frobenius Alg Equiv pow apply eq iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L42-L46

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.LKMid.unramifiedPadicFrobeniusAlgEquiv_pow_apply_eq_iterate (r : ℕ) (hr : 0 < r) (i : ℕ) (y : Qr p r) :
    (frobQEquiv p r hr ^ i) y = (⇑(frobQ p r))^[i] y := by sorry
