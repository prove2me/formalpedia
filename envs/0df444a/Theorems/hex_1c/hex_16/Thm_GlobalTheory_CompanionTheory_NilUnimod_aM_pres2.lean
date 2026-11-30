-- Prove2me | Theorems.hex_1c.hex_16.Thm_GlobalTheory_CompanionTheory_NilUnimod_aM_pres2
-- name    : GlobalTheory.CompanionTheory.NilUnimod.aM_pres2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:09.955132+00:00
-- url     : https://prove2.me/theorems/1c16ba3b-b033-5b04-b2ad-d7a54e3165d5
-- title:
--   Nil Unimod: a M pres2
-- statement:
--   The Nil Unimod construction uses the a M pres2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L288-L293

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

theorem GlobalTheory.CompanionTheory.NilUnimod.aM_pres2 {W₂ : Submodule ℂ (Fin n → ℂ)} {P Q R : Mat n} (h : Tri P Q R)
    (h2 : ∀ v, v ∈ W₂ ↔ R *ᵥ v = 0) (t s : ℂ) :
    ∀ v ∈ W₂, aM P Q R t s *ᵥ v ∈ W₂ := by sorry
