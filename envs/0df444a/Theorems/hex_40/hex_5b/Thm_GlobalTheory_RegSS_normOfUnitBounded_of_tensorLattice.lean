-- Prove2me | Theorems.hex_40.hex_5b.Thm_GlobalTheory_RegSS_normOfUnitBounded_of_tensorLattice
-- name    : GlobalTheory.RegSS.normOfUnitBounded_of_tensorLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:03:40.548375+00:00
-- url     : https://prove2.me/theorems/405b0b25-60c7-5196-9a37-eb8c2a1b9412
-- title:
--   Reg SS: norm Of Unit Bounded of tensor Lattice
-- statement:
--   The Reg SS construction uses the norm Of Unit Bounded of tensor Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormOneBoundedOfUnitBoundedOfAdelicLattice.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormOneBoundedOfUnitBoundedOfAdelicLattice.lean#L57-L66

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS

theorem GlobalTheory.RegSS.normOfUnitBounded_of_tensorLattice :
    GlobalTheory.RegSS.TensorLattice → GlobalTheory.RegSS.NormOfUnitBounded := by sorry
