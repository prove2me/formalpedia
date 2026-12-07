-- Prove2me | Theorems.hex_34.hex_83.Thm_GlobalTheory_CompanionTheory_HalfWeight_exists_row
-- name    : GlobalTheory.CompanionTheory.HalfWeight.exists_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:03.311415+00:00
-- url     : https://prove2.me/theorems/3483bf1f-49ae-5644-85d5-d06eadd60a01
-- title:
--   Half Weight: exists row
-- statement:
--   The Half Weight construction uses the exists row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldedIdentityOf.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldedIdentityOf.lean#L27-L31

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_2b.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldedIdentityOf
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.exists_row (L : ℕ) (p : Idx L) : ∃ g : SL(2, ℤ), g 1 0 = L * p.1.2 ∧ g 1 1 = p.1.1 := by sorry
