-- Prove2me | solution 2 for PI.IwaMeasEx.Wau.emb_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T03:18:24.281889+00:00
-- url     : https://prove2.me/submissions/9cd592c2-f63c-40f7-bcbd-41c721dc8d03

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open scoped TensorProduct
variable {F E B : Type} [Field F] [Field E] [Algebra F E] [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

theorem solution (x : E ⊗[F] B) : emb b (coord b x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [emb]
  | tmul e a =>
    simp only [emb, coord, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.sum_repr]
  | add x y hx hy =>
    simp only [emb, map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]

