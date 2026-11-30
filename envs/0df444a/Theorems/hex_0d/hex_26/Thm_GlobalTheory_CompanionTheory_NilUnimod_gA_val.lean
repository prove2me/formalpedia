-- Prove2me | Theorems.hex_0d.hex_26.Thm_GlobalTheory_CompanionTheory_NilUnimod_gA_val
-- name    : GlobalTheory.CompanionTheory.NilUnimod.gA_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:05:12.836352+00:00
-- url     : https://prove2.me/theorems/0d26c3cf-87b7-53c5-af71-08143ef49f1f
-- title:
--   Nil Unimod: g A val
-- statement:
--   The Nil Unimod construction uses the g A val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L314-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L314-L315

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NilUnimod.gA_val {P Q R : Mat n} (h : Tri P Q R) (t : ℂˣ) :
    (gA h t).val = aM P Q R t (t⁻¹ : ℂˣ) := by sorry
