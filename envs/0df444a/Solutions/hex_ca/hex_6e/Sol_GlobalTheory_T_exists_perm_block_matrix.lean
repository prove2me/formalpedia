-- Prove2me | solution 1 for GlobalTheory.T.exists_perm_block_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:36:35.124957+00:00
-- url     : https://prove2.me/submissions/be47b73e-1a2b-416a-aa86-0d1ad0a385b2

import Mathlib
import Definitions.hex_b3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermBlockMatrix
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_37.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermBlockMatrixStatement
import Theorems.hex_82.hex_dc.Thm_GlobalTheory_CompanionTheory_SizeCells_exists_perm_cell_sizes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {α : Type} [Fintype α] [LinearOrder α] {N : ℕ} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)] (e : (Σ i, m i) ≃ Fin N) (e' : (Σ j, m' j) ≃ Fin N) (b : SizeMatrix m m'), ∃ w : Equiv.Perm (Fin N), ∀ i j, ((Finset.univ.filter fun x : Fin N => blk e x = i ∧ blk e' (w.symm x) = j).card) = b.1 i j := by
  first | exact @GlobalTheory.CompanionTheory.SizeCells.exists_perm_cell_sizes | exact GlobalTheory.CompanionTheory.SizeCells.exists_perm_cell_sizes | (intros; apply GlobalTheory.CompanionTheory.SizeCells.exists_perm_cell_sizes <;> assumption)
end _root_.GlobalTheory.T
