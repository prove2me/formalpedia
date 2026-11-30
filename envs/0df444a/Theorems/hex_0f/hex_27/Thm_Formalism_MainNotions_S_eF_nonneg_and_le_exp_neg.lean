-- Prove2me | Theorems.hex_0f.hex_27.Thm_Formalism_MainNotions_S_eF_nonneg_and_le_exp_neg
-- name    : Formalism.MainNotions.S.eF_nonneg_and_le_exp_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:40:32.534418+00:00
-- url     : https://prove2.me/theorems/0f2779eb-624f-5fc2-ba73-0966964d483f
-- title:
--   S: e F nonneg and le exp neg
-- statement:
--   The S construction uses the e F nonneg and le exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L206-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L206-L268

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.S.eF_nonneg_and_le_exp_neg (C0 C' Cl Cg cb Cu cT CT c7 y : ℝ) (h1 : 1 ≤ C0) (hc7 : 0 < c7)
    (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) (hy1 : 1 ≤ y) (hy : L.sc.L = y ^ 8)
    (hA : (2 * C0 + 2) * Real.exp (-(L.CGam * y ^ 8)) ≤ Real.exp (-(2 * y)))
    (hB : y ≤ c7 * (8 * (L.CGam * y ^ 8))) :
    0 ≤ FrobeniusProjectedBounds.eF D C0 ∧ L.sc.b ^ (-(6 : ℝ)) ≤ Real.exp (-y) ∧
    Real.exp (-(c7 * (D.R.r : ℝ) * (D.R.f : ℝ) * Real.log (D.R.r : ℝ))) ≤ Real.exp (-y) ∧
    Real.sqrt (FrobeniusProjectedBounds.eF D C0) ≤ Real.exp (-y) := by sorry
