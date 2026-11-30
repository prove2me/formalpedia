-- Prove2me | solution 1 for Formalism.MainNotions.S.ne_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:59.017058+00:00
-- url     : https://prove2.me/submissions/deda6cb2-708a-4f8c-b470-ad65b90db49b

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
open Formalism.BasicNotions Formalism.MainNotions NumberField
namespace Formalism.MainNotions.S
theorem _root_.solution {T a c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (h : T % (a * c) ^ 2 = 1 % (a * c) ^ 2) : T ≠ a ∧ T ≠ c := by
  have h1 : a < (a * c) ^ 2 := by nlinarith [Nat.mul_le_mul ha hc, Nat.mul_le_mul_left a hc]
  have h2 : c < (a * c) ^ 2 := by nlinarith [Nat.mul_le_mul ha hc, Nat.mul_le_mul_right c ha]
  have h3 : 1 < (a * c) ^ 2 := by omega
  rw [Nat.mod_eq_of_lt h3] at h
  constructor
  · rintro rfl
    rw [Nat.mod_eq_of_lt h1] at h; omega
  · rintro rfl
    rw [Nat.mod_eq_of_lt h2] at h; omega
end Formalism.MainNotions.S
