-- Prove2me | Theorems.hex_03.hex_dc.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_measurable_mul_inv_inv
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.measurable_mul_inv_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:45:24.759473+00:00
-- url     : https://prove2.me/theorems/03dc0677-3ef5-5ecb-852d-bb7d459aee83
-- title:
--   Amp DDPf: measurable mul inv inv
-- statement:
--   The Amp DDPf construction uses the measurable mul inv inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/MeasurableMulInvInv.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/MeasurableMulInvInv.lean#L51-L56

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
import Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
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
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]

theorem Formalism.MainNotions.S.Pv.AmpDDPf.measurable_mul_inv_inv {α : Type*} [MeasurableSpace α] {f g t : α → Mt k r} (hf : Measurable f)
    (hg : Measurable g) (ht : Measurable t) :
    Measurable fun a => Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.invM (f a))
      (Formalism.FourierDecayAlt.P.B7.invM (g a))) (t a) := by sorry
