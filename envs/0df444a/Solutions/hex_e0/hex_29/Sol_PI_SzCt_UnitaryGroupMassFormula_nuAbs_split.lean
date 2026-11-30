-- Prove2me | solution 1 for PI.SzCt.UnitaryGroupMassFormula.nuAbs_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:57.471483+00:00
-- url     : https://prove2.me/submissions/049bb9f1-a844-4390-a0d4-b1bcb30396ac

import Definitions.hex_34.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Development
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Definitions.hex_b9.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_FirstCoordinateLeThreeScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.UnitaryGroupMassFormula
open PI.SzCt.W
namespace PI.SzCt.UnitaryGroupMassFormula
theorem _root_.solution (D : D7) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) :
    nuAbs D u j τ = (∑ i ∈ Finset.range (D.R.k - 1), DV.nuRow D u j τ (i + 1)) + DV.nuRow D u j τ 0 +
      ∑ i ∈ Finset.Ico D.R.k (D.R.N (j - 1)), DV.nuRow D u j τ i := by
  have hk := five_le_k D
  have hN : D.R.k ≤ D.R.N (j - 1) := by
    unfold Formalism.BasicNotions.Ranks.N
    exact Nat.le_add_right _ _
  have hr : ∑ i ∈ Finset.range D.R.k, DV.nuRow D u j τ i =
      (∑ i ∈ Finset.range (D.R.k - 1), DV.nuRow D u j τ (i + 1)) + DV.nuRow D u j τ 0 := by
    have h := Finset.sum_range_succ' (fun i => DV.nuRow D u j τ i) (D.R.k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ D.R.k)] at h
    exact h
  unfold nuAbs
  rw [← Finset.sum_range_add_sum_Ico _ hN, hr]
end PI.SzCt.UnitaryGroupMassFormula
