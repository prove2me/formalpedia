-- Prove2me | Theorems.hex_3b.hex_35.Thm_Formalism_MainNotions_flipTwoThree_blockB_le
-- name    : Formalism.MainNotions.flipTwoThree.blockB_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:24.917289+00:00
-- url     : https://prove2.me/theorems/3b352b7a-7be3-5b13-88c1-7c7e4e38aa5b
-- title:
--   flip Two Three: block B le
-- statement:
--   The flip Two Three construction uses the block B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2191-L2240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2191-L2240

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

theorem Formalism.MainNotions.flipTwoThree.blockB_le (D : D7) (u : D.what₂.Word) (Cd : ℝ) (i : ℕ) (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ)
    (hv : 0 ≤ D.host.v) :
    blockB D u Cd i s n ≤ Real.exp (Cd * D.R.f *
        ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
        (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) +
      ((∑ τ, (Real.log (hook (nuLift D u τ i)) - n τ * Real.log (D.gx.Om τ s))) +
        ((((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * Real.log 4 +
          ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) *
            Real.log (2 + 8 * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * D.host.v) +
          Real.log (thetaLocalFactorAtIndex D u i s ^ 2)) +
        ∑ τ, ((D.R.N i : ℝ) * D.R.N (i + 1)) *
          Real.log (2 * Real.exp 1 * max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1))))))) := by sorry
