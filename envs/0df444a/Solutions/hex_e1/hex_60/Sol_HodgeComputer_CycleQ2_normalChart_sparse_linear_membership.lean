-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_sparse_linear_membership
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-23T23:38:42.623855+00:00
-- url     : https://prove2.me/submissions/987a4943-edd1-4705-949f-0c67faa16bbd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_75.hex_94.Def_HodgeComputerCycleQ2SparseLinear
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Theorems.hex_ea.hex_d9.Thm_HodgeComputer_CycleQ2_normalChart_chart_divergence_membership

set_option autoImplicit false
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 HodgeComputer.NormalChart MvPolynomial

lemma linear_eq_div (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) :
    sparseLinear S W = chartDivergence S W := by
  unfold sparseLinear chartDivergence NormalChart.residue
  exact add_sub_cancel_left _ _

lemma carrier_eq_div (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) :
    sparseCarrier S W = divergenceCarrier S W := by
  unfold sparseCarrier divergenceCarrier
  rw [linear_eq_div]

theorem solution :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ 2 ≤ S.totalDegree ∧
      IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 7)) ∧
      sparseCarrier S W = F ^ 2 * Q := by
  obtain ⟨S, W, Q, hS, hShom, hdeg, hFS, hW, hchild⟩ :=
    HodgeComputer.CycleQ2.normalChart_chart_divergence_membership
  refine ⟨S, W, Q, hS, hShom, hdeg, hFS, hW, ?_⟩
  exact (carrier_eq_div S W).trans hchild
