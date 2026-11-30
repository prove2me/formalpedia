-- Prove2me | Theorems.hex_21.hex_af.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_measurable_pairMaj
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.measurable_pairMaj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:53:16.903053+00:00
-- url     : https://prove2.me/theorems/21af9b02-87ac-5449-a715-08f06a2e0133
-- title:
--   Amp DDPf: measurable pair Maj
-- statement:
--   The Amp DDPf construction uses the measurable pair Maj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/ProductFirstZerothParts.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/ProductFirstZerothParts.lean#L14-L24

import Definitions.hex_dc.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_AeInPairPair
import Definitions.hex_13.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstZerothParts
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

theorem Formalism.MainNotions.S.Pv.AmpDDPf.measurable_pairMaj (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) :
    Measurable (Formalism.MainNotions.S.Pv.AmpDD.pairMaj (k := k) (r := r) γ b) := by sorry
