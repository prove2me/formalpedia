-- Prove2me | Theorems.hex_1f.hex_9c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sigmaFinite_of_weight
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.sigmaFinite_of_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:51:09.594618+00:00
-- url     : https://prove2.me/theorems/1f9c2bb3-1275-59e0-bfe7-a565abef3b83
-- title:
--   Amp DDPf: sigma Finite of weight
-- statement:
--   The Amp DDPf construction uses the sigma Finite of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfWeight.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfWeight.lean#L18-L37

import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
variable {Y : Type*} [MeasurableSpace Y]

theorem Formalism.MainNotions.S.Pv.AmpDDPf.sigmaFinite_of_weight (ν : Measure Y) (W : Y → ℝ≥0∞) (hWm : Measurable W) (hWi : ∫⁻ y, W y ∂ν < ⊤)
    (hW0 : ν {y | W y = 0} = 0) : SigmaFinite ν := by sorry
