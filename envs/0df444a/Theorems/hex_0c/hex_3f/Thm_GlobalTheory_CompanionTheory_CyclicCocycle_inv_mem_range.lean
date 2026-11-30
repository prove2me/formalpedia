-- Prove2me | Theorems.hex_0c.hex_3f.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_inv_mem_range
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.inv_mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:55.334614+00:00
-- url     : https://prove2.me/theorems/0c3f3361-fe94-4f5f-9042-ea71f4b1403e
-- title:
--   Cyclic Cocycle: inv mem range
-- statement:
--   The Cyclic Cocycle construction uses the inv mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L93-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L93-L110

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle

theorem GlobalTheory.CompanionTheory.CyclicCocycle.inv_mem_range {E : Type*} [Field E] {n : ℕ} (Γ X : Matrix (Fin n) (Fin n) E)
    (hX : ∃ p : E[X], X = aeval Γ p) (hd : X.det ≠ 0) : ∃ q : E[X], X⁻¹ = aeval Γ q := by sorry
