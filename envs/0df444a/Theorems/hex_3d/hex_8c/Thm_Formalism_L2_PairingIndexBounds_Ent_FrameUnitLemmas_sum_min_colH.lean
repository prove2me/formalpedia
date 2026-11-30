-- Prove2me | Theorems.hex_3d.hex_8c.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_sum_min_colH
-- name    : Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.sum_min_colH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:23:07.958413+00:00
-- url     : https://prove2.me/theorems/3d8cf46e-19cc-4301-9e9c-1b229e768f23
-- title:
--   Frame Unit Lemmas: sum min col H
-- statement:
--   The Frame Unit Lemmas construction uses the sum min col H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/SumIccEqRange.lean#L71-L87

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas

theorem Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.sum_min_colH {N : ℕ} (μ : Fin N → ℕ) (hμ : Antitone μ) (c : ℕ) (hc : ∀ t, μ t ≤ c) (i : ℕ) (hi : i ≤ N) :
    ∑ k : Fin c, min (colH μ k.val) i = ∑ t : Fin N, if t.val < i then μ t else 0 := by sorry
