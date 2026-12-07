-- Prove2me | Theorems.hex_39.hex_6a.Thm_Ad3_S_PLB_abel
-- name    : Ad3.S.PLB.abel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:56.099554+00:00
-- url     : https://prove2.me/theorems/396a0538-4bb7-5f14-a703-99661862aebe
-- title:
--   PLB: abel
-- statement:
--   The PLB construction uses the abel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L202-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L202-L218

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB

theorem Ad3.S.PLB.abel (A w : ℕ → ℂ) (B : ℝ) (hA0 : A 0 = 0) (hA : ∀ n, ‖A n‖ ≤ B) (hw : Summable fun n => ‖w n‖) :
    ∑' n, (A (n + 1) - A n) * w n = ∑' n, A (n + 1) * (w n - w (n + 1)) := by sorry
