-- Prove2me | Theorems.hex_3e.hex_c9.Thm_UpperTheory_mem_satSq_iff_constantCoeff_and_linearCoeff_eq_zero
-- name    : UpperTheory.mem_satSq_iff_constantCoeff_and_linearCoeff_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:35.673541+00:00
-- url     : https://prove2.me/theorems/3ec9a0dd-05c9-5388-a3ab-ba6be557b75c
-- title:
--   Upper Theory: mem sat Sq iff constant Coeff and linear Coeff eq zero
-- statement:
--   The Upper Theory construction uses the mem sat Sq iff constant Coeff and linear Coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/MemSatSqIffConstantCoeffAndLinearCoeffEqZero.lean#L46-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/MemSatSqIffConstantCoeffAndLinearCoeffEqZero.lean#L46-L75

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_02.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerPow
import Definitions.hex_89.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MemSatSqIffConstantCoeffAndLinearCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia.Abs

theorem UpperTheory.mem_satSq_iff_constantCoeff_and_linearCoeff_eq_zero :
    ∀ (O : Type) [CommRing O] [IsDomain O] (σ : Type) [Fintype σ] (wt : σ → ℤ) (f : FA O wt),
        f ∈ satSq (x0 O wt) ↔ constantCoeff (ser f) = 0 ∧ ∀ i, coeff (Finsupp.single i 1) (ser f) = 0 := by sorry
