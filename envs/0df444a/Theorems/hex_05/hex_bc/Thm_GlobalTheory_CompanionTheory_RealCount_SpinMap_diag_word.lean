-- Prove2me | Theorems.hex_05.hex_bc.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_diag_word
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinMap.diag_word
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:43.982658+00:00
-- url     : https://prove2.me/theorems/05bc1be3-1fb3-53f9-8233-f34a79b3560e
-- title:
--   Spin Map: diag word
-- statement:
--   The Spin Map construction uses the diag word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L136-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L136-L156

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealCount.SpinMap.diag_word {Z : Type} [AddCommGroup Z] [Module ℂ Z] {S : Fin n → Fin n → Module.End ℂ V}
    {E : Fin n → Fin n → Module.End ℂ Z} (hS : Formalism.REAL.GlRel S) (hE : Formalism.REAL.GlRel E) (q : V) (z : Z)
    (μ ν : Fin n → ℂ) (hq : ∀ a, S a a q = μ a • q) (hz : ∀ a, E a a z = (μ a + ν a) • z)
    (l : List (Fin n × Fin n)) :
    ∃ m : Fin n → ℂ, ∀ a, S a a (wd (tw S) l q) = m a • wd (tw S) l q ∧
      E a a (wd (tw E) l z) = (m a + ν a) • wd (tw E) l z := by sorry
