-- Prove2me | Theorems.hex_42.hex_33.Thm_GlobalTheory_SepReal_BoostHilbertSchmidtTrace_mul_mem
-- name    : GlobalTheory.SepReal.BoostHilbertSchmidtTrace.mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:16:41.807937+00:00
-- url     : https://prove2.me/theorems/42333613-9798-554d-890b-0984361e9fe1
-- title:
--   Boost Hilbert Schmidt Trace: mul mem
-- statement:
--   The Boost Hilbert Schmidt Trace construction uses the mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoostDecompositionNormBoundOfEmbeddingLaws.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoostDecompositionNormBoundOfEmbeddingLaws.lean#L63-L70

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPositiveBlockColumnEqStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoostDecompositionNormBoundOfEmbeddingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.BoostHilbertSchmidtTrace

theorem GlobalTheory.SepReal.BoostHilbertSchmidtTrace.mul_mem {m : ℕ} {ε : Fin m → Bool} {g h : Matrix (Fin m) (Fin m) ℂ} (hg : g ∈ UJset ε) (hh : h ∈ UJset ε) :
    g * h ∈ UJset ε := by sorry
