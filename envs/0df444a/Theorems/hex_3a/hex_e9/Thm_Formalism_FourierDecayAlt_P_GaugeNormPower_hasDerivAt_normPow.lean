-- Prove2me | Theorems.hex_3a.hex_e9.Thm_Formalism_FourierDecayAlt_P_GaugeNormPower_hasDerivAt_normPow
-- name    : Formalism.FourierDecayAlt.P.GaugeNormPower.hasDerivAt_normPow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:04.74677+00:00
-- url     : https://prove2.me/theorems/3ae91c0e-4520-5b0d-a040-b6fc4bc97e73
-- title:
--   Gauge Norm Power: has Deriv At norm Pow
-- statement:
--   The Gauge Norm Power construction uses the has Deriv At norm Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtNormPow.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtNormPow.lean#L11-L35

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GaugeNormPower
open Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.GaugeNormPower.hasDerivAt_normPow (z v : ℂ) (hz : z ≠ 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ‖z + t • v‖ ^ n)
      ((n : ℝ) * ‖z‖ ^ n * ((v * conj z).re / ‖z‖ ^ 2)) 0 := by sorry
