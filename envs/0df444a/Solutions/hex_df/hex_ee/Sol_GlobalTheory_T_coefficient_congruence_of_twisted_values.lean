-- Prove2me | solution 1 for GlobalTheory.T.coefficient_congruence_of_twisted_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:20:17.749275+00:00
-- url     : https://prove2.me/submissions/eb4d8031-4d70-4ec1-a973-179635d6e7f2

import Mathlib
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValuesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b4.hex_43.Thm_GlobalTheory_KZ_CoefVal_coeff_cg_of_values
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (F : PowerSeries (Qbar l)) (k m₁ : ℕ), (∀ n, F.coeff n ∈ c.O) → (∀ m, m₁ ≤ m → ∀ z : Qbar l, IsPrimitiveRoot z (l ^ m) → Cg k (tval F (l ^ (3 * m)) z) 0) → ∀ n, Cg k (F.coeff n) 0 := by
  first | exact @GlobalTheory.KZ.CoefVal.coeff_cg_of_values | exact GlobalTheory.KZ.CoefVal.coeff_cg_of_values | (intros; apply GlobalTheory.KZ.CoefVal.coeff_cg_of_values <;> assumption)
end _root_.GlobalTheory.T
