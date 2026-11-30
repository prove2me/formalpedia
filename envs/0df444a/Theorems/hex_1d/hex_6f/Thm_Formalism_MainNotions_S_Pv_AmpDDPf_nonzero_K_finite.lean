-- Prove2me | Theorems.hex_1d.hex_6f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_nonzero_K_finite
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.nonzero_K_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:19:38.265622+00:00
-- url     : https://prove2.me/theorems/1d6ff611-a3cf-5607-bb09-8d3c428c6a3d
-- title:
--   Amp DDPf: nonzero K finite
-- statement:
--   The Amp DDPf construction uses the nonzero K finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/NonzeroKFinite.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/NonzeroKFinite.lean#L13-L45

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
import Definitions.hex_35.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NonzeroKFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants

theorem Formalism.MainNotions.S.Pv.AmpDDPf.nonzero_K_finite : Formalism.MainNotions.S.Pv.AmpDD.NzKF := by sorry
