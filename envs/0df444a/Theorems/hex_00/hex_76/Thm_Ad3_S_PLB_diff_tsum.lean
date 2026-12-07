-- Prove2me | Theorems.hex_00.hex_76.Thm_Ad3_S_PLB_diff_tsum
-- name    : Ad3.S.PLB.diff_tsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:31.908475+00:00
-- url     : https://prove2.me/theorems/00766df1-f777-5084-a03a-9bf035e05ae2
-- title:
--   PLB: diff tsum
-- statement:
--   The PLB construction uses the diff tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L220-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean#L220-L242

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

theorem Ad3.S.PLB.diff_tsum (F : ℕ → ℂ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hF : ∀ k, Differentiable ℂ (F k))
    (hb : ∀ k s, -1 < s.re → ‖F k s‖ ≤ A * (1 + ‖s‖) ^ 3 * ((k : ℝ) + 1) ^ (-s.re - 2)) :
    DifferentiableOn ℂ (fun s => ∑' k, F k s) (HP (-1)) := by sorry
