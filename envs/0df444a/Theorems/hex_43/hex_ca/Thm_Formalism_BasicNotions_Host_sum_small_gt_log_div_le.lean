-- Prove2me | Theorems.hex_43.hex_ca.Thm_Formalism_BasicNotions_Host_sum_small_gt_log_div_le
-- name    : Formalism.BasicNotions.Host.sum_small_gt_log_div_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:01:29.775747+00:00
-- url     : https://prove2.me/theorems/43ca41c8-f6ab-4ced-9bd2-f262e3648836
-- title:
--   Host: sum small gt log div le
-- statement:
--   The Host construction uses the sum small gt log div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L18-L35

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)

theorem Formalism.BasicNotions.Host.sum_small_gt_log_div_le {B : ℕ} (hB : 1 ≤ B) (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ H.small ∧ B < p) :
    ∑ p ∈ T, Real.log p / ((p : ℝ) - 1) ≤ 4 * Real.log H.rdE / B := by sorry
