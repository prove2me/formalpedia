-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TyFinRow.eo_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:52:51.491691+00:00
-- url     : https://prove2.me/submissions/fd499193-55cb-4ca5-b24a-854afe300635

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_a5.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainIndependenceStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinRow
theorem solution {m j N o : ℕ} (h : m + j = N) (ho : o ≤ m) (x : Fin m ⊕ Fin j) :
    ((eo h ho x : Fin N) : ℕ) = posFn j o x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
