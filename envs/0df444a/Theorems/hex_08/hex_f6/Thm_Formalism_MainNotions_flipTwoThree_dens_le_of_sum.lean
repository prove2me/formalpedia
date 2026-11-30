-- Prove2me | Theorems.hex_08.hex_f6.Thm_Formalism_MainNotions_flipTwoThree_dens_le_of_sum
-- name    : Formalism.MainNotions.flipTwoThree.dens_le_of_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:34.946506+00:00
-- url     : https://prove2.me/theorems/08f6d062-4c35-55d7-81db-bb3bf28290b3
-- title:
--   flip Two Three: dens le of sum
-- statement:
--   The flip Two Three construction uses the dens le of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1872-L1902
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1872-L1902

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.dens_le_of_sum (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (Th e0 : (Gx D i → ℂ) → ℂ) (κ : ℂ) (n : ℕ) (c : Fin n → ℂ)
    (x : Fin n → Gx D i → ℂ) (h : ∀ z, Th z = κ * ∑ k, c k * flipTwoThree.trans D i s (x k) e0 z) (M : ℝ)
    (hM : ∀ z, dens D i s e0 z ≤ M) (z : Gx D i → ℂ) :
    dens D i s Th z ≤ ‖κ‖ ^ 2 * (∑ k, ‖c k‖) ^ 2 * M := by sorry
