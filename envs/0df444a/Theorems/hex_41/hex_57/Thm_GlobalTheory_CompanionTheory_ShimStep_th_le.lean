-- Prove2me | Theorems.hex_41.hex_57.Thm_GlobalTheory_CompanionTheory_ShimStep_th_le
-- name    : GlobalTheory.CompanionTheory.ShimStep.th_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:58.256848+00:00
-- url     : https://prove2.me/theorems/4157532f-72d3-5569-8420-e050aa1ca032
-- title:
--   Shim Step: th le
-- statement:
--   The Shim Step construction uses the th le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L142-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L142-L157

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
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
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.th_le {C : ℝ} {ν : ℕ} (hν : ν ≤ 1) {z : ℍ} (h1 : 1 ≤ Ht z) (h2 : z.im⁻¹ ≤ Ht z)
    {x : ℝ} (hx : x ≤ C * z.im ^ (-((ν : ℝ) + 1) / 2)) : x ≤ |C| * Ht z := by sorry
