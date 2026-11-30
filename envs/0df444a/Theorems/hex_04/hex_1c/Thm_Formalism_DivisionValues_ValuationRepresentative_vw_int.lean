-- Prove2me | Theorems.hex_04.hex_1c.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_int
-- name    : Formalism.DivisionValues.ValuationRepresentative.vw_int
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:46:44.499666+00:00
-- url     : https://prove2.me/theorems/041ca8e9-8de4-4e31-ad62-6544bcce45a7
-- title:
--   Valuation Representative: vw int
-- statement:
--   The Valuation Representative construction uses the vw int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/ValBasic.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/ValBasic.lean#L83-L87

import Mathlib
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.ValuationRepresentative
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.DivisionValues.ValuationRepresentative.vw_int (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    vw w (x : K) = FractionalIdeal.count K w
      ((Ideal.span {x} : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by sorry
