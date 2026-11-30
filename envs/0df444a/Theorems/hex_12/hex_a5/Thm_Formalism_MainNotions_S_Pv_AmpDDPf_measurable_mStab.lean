-- Prove2me | Theorems.hex_12.hex_a5.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_measurable_mStab
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.measurable_mStab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:51:07.546906+00:00
-- url     : https://prove2.me/theorems/12a5ab61-58f2-50f0-bccf-b7643e6795a0
-- title:
--   Amp DDPf: measurable m Stab
-- statement:
--   The Amp DDPf construction uses the measurable m Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfWeight.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfWeight.lean#L47-L56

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

theorem Formalism.MainNotions.S.Pv.AmpDDPf.measurable_mStab (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (mStab (k := k) (r := r) γ) := by sorry
