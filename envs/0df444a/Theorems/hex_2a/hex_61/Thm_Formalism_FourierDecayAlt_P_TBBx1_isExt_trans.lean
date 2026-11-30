-- Prove2me | Theorems.hex_2a.hex_61.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_trans
-- name    : Formalism.FourierDecayAlt.P.TBBx1.isExt_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T17:55:54.242586+00:00
-- url     : https://prove2.me/theorems/2a616052-7265-474c-8a5a-d20839ad2049
-- title:
--   TBBx1: is Ext trans
-- statement:
--   The TBBx1 construction uses the is Ext trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinLeTruncatedExponential.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MinLeTruncatedExponential.lean#L36-L43

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_ac.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegrableOnIoiTruncatedPowerMoment
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_8d.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinLeTruncatedExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx1
open Finset Filter Topology MeasureTheory Real
open Formalism.FourierDecayAlt.TBB
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
variable {P : M.Par} {l0 : ℕ} {Y : Finset ℝ} {N : ℕ}

theorem Formalism.FourierDecayAlt.P.TBBx1.isExt_trans {m₁ m₂ : ℕ} {w w' w'' : List C.Letter} (h1 : IsExt P l0 Y N m₁ w w')
    (h2 : IsExt P l0 Y N m₂ w' w'') : IsExt P l0 Y N (m₁ + m₂) w w'' := by sorry
