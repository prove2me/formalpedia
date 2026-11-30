-- Prove2me | Theorems.hex_48.hex_74.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_hsNormSq_smul
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.hsNormSq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:23:04.389236+00:00
-- url     : https://prove2.me/theorems/4874fc05-6521-4e81-a8fb-53cdba544ce4
-- title:
--   Frame Bound From Bessel Torus: hs Norm Sq smul
-- statement:
--   The Frame Bound From Bessel Torus construction uses the hs Norm Sq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BcWeightEqZeroOf.lean#L97-L102

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.hsNormSq_smul {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (C : ℂ) (A : Wq →L[ℂ] Wp) :
    hsNormSq (C • A) = ‖C‖ ^ 2 * hsNormSq A := by sorry
