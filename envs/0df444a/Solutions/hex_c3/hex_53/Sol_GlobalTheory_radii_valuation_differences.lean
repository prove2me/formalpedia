-- Prove2me | solution 1 for GlobalTheory.radii_valuation_differences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:05:23.104835+00:00
-- url     : https://prove2.me/submissions/f455eb00-94da-4b7e-a6f9-4cae6715d99e

import Mathlib
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RadiiValuationDifferences
import Theorems.hex_30.hex_6e.Thm_GlobalTheory_RadiiIdentities_exponent_integral
import Theorems.hex_31.hex_4c.Thm_GlobalTheory_RadiiIdentities_radii_sum
import Theorems.hex_11.hex_b1.Thm_GlobalTheory_RadiiIdentities_slope_identity
import Theorems.hex_33.hex_9f.Thm_GlobalTheory_RadiiIdentities_val_other_prime
import Theorems.hex_d9.hex_bf.Thm_GlobalTheory_RadiiIdentities_weight_forms_agree
import Theorems.hex_da.hex_69.Thm_GlobalTheory_RadiiIdentities_binomial_differences

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds
open GlobalTheory
open RadiiIdentities
namespace GlobalTheory
theorem _root_.solution :
    Formalism.L2.FormalSeriesBounds.EInt ∧ I1 ∧ I2 ∧ ValOther ∧ WeightConditionIff ∧ F5 :=
  ⟨exponent_integral, radii_sum, slope_identity, val_other_prime, weight_forms_agree,
    binomial_differences⟩
end GlobalTheory
