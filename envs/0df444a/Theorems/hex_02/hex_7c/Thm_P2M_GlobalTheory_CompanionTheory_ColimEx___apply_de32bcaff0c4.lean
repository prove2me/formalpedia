-- Prove2me | Theorems.hex_02.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_ColimEx___apply_de32bcaff0c4
-- name    : P2M_GlobalTheory_CompanionTheory_ColimEx___apply_de32bcaff0c4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:25:21.387211+00:00
-- url     : https://prove2.me/theorems/027c9099-9792-549e-877d-2293331641bd
-- title:
--   P2 M Global Theory Companion Theory Colim Ex   apply de32bcaff0c4: P2 M Global Theory Companion Theory Colim Ex   apply de32bcaff0c4
-- statement:
--   The P2 M Global Theory Companion Theory Colim Ex   apply de32bcaff0c4 construction uses the P2 M Global Theory Companion Theory Colim Ex   apply de32bcaff0c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L62-L63

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))

theorem P2M_GlobalTheory_CompanionTheory_ColimEx___apply_de32bcaff0c4 (n : ℕ) (x : G n) :
    ι f n x = Ring.DirectLimit.of G (fun i j h => trR f i j h) n x := by sorry

alias «GlobalTheory».«CompanionTheory».«ColimEx».«ι_apply» := P2M_GlobalTheory_CompanionTheory_ColimEx___apply_de32bcaff0c4
