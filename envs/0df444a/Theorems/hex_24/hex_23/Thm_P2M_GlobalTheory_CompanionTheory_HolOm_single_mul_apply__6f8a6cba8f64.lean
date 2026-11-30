-- Prove2me | Theorems.hex_24.hex_23.Thm_P2M_GlobalTheory_CompanionTheory_HolOm_single_mul_apply__6f8a6cba8f64
-- name    : P2M_GlobalTheory_CompanionTheory_HolOm_single_mul_apply__6f8a6cba8f64
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:44.394594+00:00
-- url     : https://prove2.me/theorems/2423a4a6-38e2-5d8a-97e3-b29139e7d9f1
-- title:
--   P2 M Global Theory Companion Theory Hol Om single mul apply  6f8a6cba8f64: P2 M Global Theory Companion Theory Hol Om single mul apply  6f8a6cba8f64
-- statement:
--   The P2 M Global Theory Companion Theory Hol Om single mul apply  6f8a6cba8f64 construction uses the P2 M Global Theory Companion Theory Hol Om single mul apply  6f8a6cba8f64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L104-L108

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem P2M_GlobalTheory_CompanionTheory_HolOm_single_mul_apply__6f8a6cba8f64 (a b r c : Fin n) (z : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.single a b (1 : ℂ) * z) r c = if r = a then z b c else 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«HolOm».«single_mul_apply'» := P2M_GlobalTheory_CompanionTheory_HolOm_single_mul_apply__6f8a6cba8f64
