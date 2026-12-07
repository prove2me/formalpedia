-- Prove2me | Theorems.hex_05.hex_1c.Thm_GlobalTheory_BKReal_descN_eq_X_pow_mul_iterate_derivative
-- name    : GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:24.81672+00:00
-- url     : https://prove2.me/theorems/051c11cd-132e-5547-af35-a7abfe0a4abb
-- title:
--   BKReal: desc N eq X pow mul iterate derivative
-- statement:
--   The BKReal construction uses the desc N eq X pow mul iterate derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivative.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivative.lean#L17-L24

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open GlobalTheory GlobalTheory.BKReal

theorem GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative :
    ∀ (K : Type) [NormedField K] (p : ℕ) (f : K⟦X⟧), descN K p f = X ^ p * (⇑(derivative K))^[p] f := by sorry
