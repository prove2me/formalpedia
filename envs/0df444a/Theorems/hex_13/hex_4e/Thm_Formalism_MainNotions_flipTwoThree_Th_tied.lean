-- Prove2me | Theorems.hex_13.hex_4e.Thm_Formalism_MainNotions_flipTwoThree_Th_tied
-- name    : Formalism.MainNotions.flipTwoThree.Th_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:22.496371+00:00
-- url     : https://prove2.me/theorems/134ee4d5-b8e4-5d9e-a3db-9fc4b56fdbb2
-- title:
--   flip Two Three: Th tied
-- statement:
--   The flip Two Three construction uses the Th tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1904-L1917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1904-L1917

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

theorem Formalism.MainNotions.flipTwoThree.Th_tied (D : D7) (u : D.what₂.Word) (X : KerData D u) (Cd : ℝ) (h5 : adm5 X Cd) (hS : ThetaSupremumBound D)
    (i : ℕ) (hi : i < D.R.m) (s) (L) (L') (hth : (D.fm u).thFree i s L L' = thetaLocalFactorAtIndex D u i s) (z) :
    dens D i s (X.Th i s L L') z ≤ Real.exp (Cd * D.R.f *
      ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
      (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) *
      ((4 : ℝ) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      thetaLocalFactorAtIndex D u i s ^ 2) := by sorry
