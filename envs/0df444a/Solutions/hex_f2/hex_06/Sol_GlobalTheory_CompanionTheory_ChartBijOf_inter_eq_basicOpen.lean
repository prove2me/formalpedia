-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.inter_eq_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:13:23.49883+00:00
-- url     : https://prove2.me/submissions/21ba5057-1cd7-4a08-9fd9-7f75034925bf

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (c : BChart q i π d V) (k : Fin d) (T : Finset (Fin d)) :
    c.C k ⊓ T.inf c.C = Y.basicOpen (∏ j ∈ T, c.u k j) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, inf_top_eq, Finset.prod_empty, Scheme.basicOpen_of_isUnit _ isUnit_one]
  | insert j T hj ih =>
    rw [Finset.inf_insert, Finset.prod_insert hj, Scheme.basicOpen_mul, ← ih, ← c.inter k j,
      inf_inf_distrib_left]
end GlobalTheory.CompanionTheory.ChartBijOf
