-- Prove2me | Theorems.hex_06.hex_03.Thm_UpperTheory_V_Pr_T_curveOverSeries
-- name    : UpperTheory.V.Pr.T.curveOverSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:19.935279+00:00
-- url     : https://prove2.me/theorems/0603da6e-2de1-4638-a9e9-80c785d01a05
-- title:
--   T: curve Over Series
-- statement:
--   The T construction uses the curve Over Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/CurveOverSeries.lean#L8-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/CurveOverSeries.lean#L8-L81

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_StalkGenericPointSpecializesOfSpecializes
import Definitions.hex_aa.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveOverSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
open IsLocalRing

theorem UpperTheory.V.Pr.T.curveOverSeries :
    ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Finite (IsLocalRing.ResidueField R)]
      (p : ℕ) [Fact p.Prime] [CharP R p], ringKrullDim R = 1 →
      ∃ f : PowerSeries (ZMod p) →+* R, Function.Injective f ∧ IsLocalHom f ∧ f.Finite := by sorry
