-- Prove2me | Theorems.hex_19.hex_61.Thm_UpperTheory_spansCot_of_linear_terms_nondegenerate
-- name    : UpperTheory.spansCot_of_linear_terms_nondegenerate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:42:37.591263+00:00
-- url     : https://prove2.me/theorems/196112ab-6acf-5da6-9fd9-c23c79f575d8
-- title:
--   Upper Theory: spans Cot of linear terms nondegenerate
-- statement:
--   The Upper Theory construction uses the spans Cot of linear terms nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/SpansCotOfLinearTermsNondegenerate.lean#L82-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/SpansCotOfLinearTermsNondegenerate.lean#L82-L121

import Definitions.hex_89.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MemSatSqIffConstantCoeffAndLinearCoeffEqZero
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_46.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SpansCotOfLinearTermsNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia.Abs

theorem UpperTheory.spansCot_of_linear_terms_nondegenerate :
    ∀ (O : Type) [CommRing O] [IsDomain O] (σ : Type) [Fintype σ] (wt : σ → ℤ) (j : ℤ) (κ : Type) [Finite κ] (F : κ → FA O wt),
        (∀ k, F k ∈ Fgr O wt j) → (∀ k, x0 O wt (F k) = 0) →
        (∀ d : σ → O, (∀ i, wt i ≠ j → d i = 0) → (∀ k, ∑ i, coeff (Finsupp.single i 1) (ser (F k)) * d i = 0) → d = 0) →
        SpansCot (x0 O wt) (Fgr O wt) j F := by sorry
