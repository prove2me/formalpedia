-- Prove2me | solution 1 for GlobalTheory.Mean4.EqualCoeff.ev_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:25.276165+00:00
-- url     : https://prove2.me/submissions/a79403b4-a44c-4cdb-94cc-67b1f8c7f0d1

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mean4.EqualCoeff
theorem _root_.solution (σ : Equiv.Perm ι) (u : ι → Fin N → ℝ) (P : Pol ι N) :
    ev (fun τ => u (σ τ)) P = ev u (rename (fun x : ι × Fin N => (σ x.1, x.2)) P) := by
  unfold ev
  rw [eval_rename]
  rfl
end GlobalTheory.Mean4.EqualCoeff
