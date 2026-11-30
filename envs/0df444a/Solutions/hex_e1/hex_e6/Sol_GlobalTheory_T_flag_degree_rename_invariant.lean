-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_rename_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:46.197887+00:00
-- url     : https://prove2.me/submissions/10848372-47ae-4c6a-807b-60be862aa110

import Mathlib
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_22.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariantStatement
import Theorems.hex_f7.hex_f8.Thm_GlobalTheory_FlagPerm_degFl_rename_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (σ : Equiv.Perm ι) (F : Pol ι N), degFl ι N (rename (Prod.map σ id) F) = degFl ι N F := by
  first | exact @GlobalTheory.FlagPerm.degFl_rename_perm | exact GlobalTheory.FlagPerm.degFl_rename_perm | (intros; apply GlobalTheory.FlagPerm.degFl_rename_perm <;> assumption)
end _root_.GlobalTheory.T
