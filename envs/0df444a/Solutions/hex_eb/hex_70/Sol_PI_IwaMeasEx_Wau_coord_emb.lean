-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.coord_emb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:50:57.753261+00:00
-- url     : https://prove2.me/submissions/ff9921ec-6b5e-4616-8f2e-2e2cae0ee391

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

theorem solution (c : ι → B) : coord b (emb b c) = c := by
  funext k
  simp [emb, coord, map_sum, Module.Basis.repr_self, Finsupp.single_apply]

